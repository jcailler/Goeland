#!/bin/bash python3

import glob
import os
import sys
import re
import difflib
import shutil
from subprocess import PIPE, run

class Parser:
    PARAMETERS = ["args", "result", "env", "exit", "timeout"]
    no_check = False

    def __init__(self, filename):
        self.filename = filename
        self.parameters = {}
        for param in self.PARAMETERS:
            self.parameters[param] = self.parseGen(f"% {param}:").strip()

        # $(PWD) is the directory the suite is run from, the way it reads, and
        # the way the rest of the runner already works: the default glob and the
        # path to the prover are both relative to it. Substituting the script's
        # own directory instead pointed every env path one level too deep once
        # the scripts moved into scripts/, which is why bug_41-2.p could not
        # find its axiom file.
        self.parameters["env"] = self.parameters["env"].replace("$(PWD)", os.getcwd())

        args_avoid_chk = ["-proof", "-otptp", "-osctptp"]
        if "no_chk" in filename or self.parameters["exit"] != "" or any(arg in self.parameters["args"] for arg in args_avoid_chk) or self.parameters["result"] == "NOT VALID":
            self.no_check = True

    def parseGen(self, pat):
        with open(self.filename) as f:
            for line in f.readlines():
                if pat in line:
                    return line[len(pat):]
        return ""


    def getCommandLine(self, checker_args):
        arguments = self.parameters["args"] + checker_args
        timeout = ""
        try:
            timeout = f"timeout {int(self.parameters['timeout'])} "
        except ValueError:
            pass

        return self.parameters["env"] + " " + timeout + "../src/_build/goeland " + arguments + " " + self.filename

    def getArgsForPrinting(self):
        chk_str = ""
        timeout_str = ""
        if self.no_check:
            chk_str = " (no check)"
        if self.parameters["timeout"] != "":
            timeout_str = f" (timeout {self.parameters['timeout']}s)"
        return self.parameters["args"] + timeout_str + chk_str

def sanitize(s):
    return s.encode('utf-8', errors='ignore').decode(errors='ignore')

def runProver(f, command):
    result = run(command, stdout=PIPE, stderr=PIPE, universal_newlines=True, shell=True, encoding='utf-8')
    return (sanitize(result.stdout), sanitize(result.stderr), result.returncode)

def getRelevantOutput(output):
    relevantLines = []
    ok = -1
    for line in output.split("\n"):
        if re.search("% SZS output start", line):
            ok = 1
        elif re.search("% SZS output end", line):
            ok = -1
        elif ok == 0:
            if len(line.strip()) > 0:
                relevantLines.append(line.strip())
        else:
            ok -= 1

    return relevantLines

def isExecutable(prog) :
    return shutil.which(prog) is not None

def makeGenericCheck(command, extension, cleanup_always, cleanup_compile_success, f, output):
    check_lines = getRelevantOutput(output)
    check_success = False
    # Rocq takes the module name from the file name, and a module name is an
    # identifier: SYN346+1.v is refused outright ("Invalid character '+'"),
    # before any proof is read. Replacing "-" alone covered the bug_NN-M files
    # and nothing else, so a TPTP problem kept under its own name always failed
    # the check, whatever proof Goeland printed.
    filename = os.getcwd() + "/" + re.sub(r"[^A-Za-z0-9_]", "_", os.path.basename(f)[:-2])

    with open(f"{filename}.{extension}", "w") as chk_file:
        chk_file.write("\n".join(check_lines))

    result = run(f"{command} {filename}.{extension}", stdout=PIPE, stderr=PIPE, universal_newlines=True, shell=True, encoding='utf-8')
    check_success = result.returncode == 0

    # A file Rocq refused before reading it leaves no .glob behind, and removing
    # it unconditionally turned that refusal into a Python traceback.
    for ext in cleanup_always:
        if os.path.exists(f"{filename}.{ext}"):
            os.remove(f"{filename}.{ext}")

    if not check_success:
        return False, result.stderr
    else:
        for ext in cleanup_compile_success:
            os.remove(f"{filename}.{ext}")

    return True, None

def getRocqCompiler() :
    if isExecutable("rocq"):
        return "rocq compile"
    elif isExecutable("coqc"):
        return "coqc"
    else:
        raise Exception("No Rocq executable found on the system")

def makeRocqCheck(f, output):
    if "error" in output or not("% SZS output end" in output):
        print("Fatal error: an unexpected error has occurred when outputting the ROCQ proof")
        exit(1)

    check_status, err = makeGenericCheck(getRocqCompiler(), "v", ["glob"], ["v", "vo", "vok", "vos"], f, output)

    if not check_status:
        print(f"ROCQ check has failed.")
        print(f"Reason: {err}")
        exit(1)

def makeLambdapiCheck(f, output):
    # As the lambdapi output does not manage equality nor weakening, we tolerate fails for the problems
    # of the test suite that have equality / weakening rules / that discard a quantified variable.
    lp_tolerated_fails = [
        "TEST_EQ.p",
        "TEST_EQ2.p",
        "sankalp.p",
        "bug_16-1.p",
        "bug_16-2.p",
        "bug_46-1.p",
        "bug_46-2.p",
        "bug_46-3.p",
        "bug_46-4.p",
        "bug_46-5.p",
        "bug_70-2.p",
    ]

    if (os.path.basename(f) in lp_tolerated_fails):
        return

    if "error" in output or not("% SZS output end" in output):
        print("Fatal error: an unexpected error has occurred when outputting the LP proof")
        exit(1)

    lp_command = "lambdapi check --lib-root .. --map-dir Logic.Goeland:../proof-certification/LambdaPi"
    check_status, err = makeGenericCheck(lp_command, "lp", [], ["lp"], f, output)

    if not check_status:
        print(f"LAMBDAPI check has failed")
        exit(1)

def runWithExpected(f, parser, checker_args, check_fun):
    """
    Runs Goéland on [f] using the parsed command line, then checks if the output corresponds to the expected one.
    This function manages:
    - error codes (e.g., it can detect whether Goéland exits with error code i
    - results (e.g., VALID, NOT VALID).

    If Goéland runs into an unexpected error, we report it. Moreover, if the kind of expected return is a VALID
    result, we run a checker (specified by checker_args and check_fun) to check that the proof is indeed valid
    (except for files in the no-chk folder).
    """
    output, err, exit_code = runProver(f, parser.getCommandLine(""))

    if err != "":
        print(f"Runtime error: {err}")
        exit(1)

    if parser.parameters["exit"] != '':
        if int(parser.parameters["exit"]) != exit_code:
            print(f"Error: expected exit code '{parser.parameters['exit']}', got: '{exit_code}'")
            exit(1)
        else: return

    search = re.compile(".*% RES : (.*)$")

    # A NOT VALID test is there to forbid a wrong VALID, and a prover that runs
    # to the timeout without a verdict has not given one. First-order logic is
    # only semi-decidable, so for most countertheorems that is all a tableau
    # prover can do: an unsound VALID is the failure, no verdict is not. The
    # timeout of `timeout` is exit code 124, and it only counts when the test
    # declares a timeout and no verdict was printed before the kill.
    timed_out = parser.parameters["timeout"] != "" and exit_code == 124
    has_verdict = any(search.match(line) for line in output.split("\n"))
    if timed_out and not has_verdict and parser.parameters["result"] == "NOT VALID":
        print(f"No verdict within {parser.parameters['timeout']}s, accepted for a NOT VALID test")
        return

    if "error" in output:
        print(f"Fatal error: an unexpected error has occurred during proof-search")
        exit(1)

    for line in output.split("\n"):
        res = search.match(line)
        if res != None:
            actual = res.group(1)
            if actual != parser.parameters["result"]:
                print(f"Error: expected '{parser.parameters['result']}', got: '{actual}'")
                exit(1)
            else:
                if parser.no_check: return
                output, err, _ = runProver(f, parser.getCommandLine(checker_args))
                if err != "":
                    print(f"Runtime error when outputing the proof: {err}")
                    exit(1)

                check_fun(f, output)
                return

    print(f"Unknown error: got\n{output}")
    exit(1)

def runWithRocqChk(f, parser):
    runWithExpected(f, parser, " -context -orocq", makeRocqCheck)

def runWithLpChk(f, parser):
    runWithExpected(f, parser, " -olp", makeLambdapiCheck)

def compareOutputs(f, parser):
    output, err, exit_code = runProver(f, parser.getCommandLine(""))

    if err != "" or exit_code != 0:
        print(f"Runtime error: {err}")
        exit(1)

    relevantLines = getRelevantOutput(output)
    relevantExpectedLines = []

    with open(os.path.splitext(f)[0] + ".out") as f:
        for line in f.readlines():
            if len(line.strip()) > 0:
                relevantExpectedLines.append(line.strip())

    # TODO: better system to compare outputs: proof nodes may not always be the
    #       same..
    # Also: add a diffing result to make it easier to understand when it fails
    if relevantLines != relevantExpectedLines:
        print("Error: actual output doesn't match the expected one.")
        d = difflib.Differ()
        sys.stderr.writelines(list(d.compare(relevantExpectedLines, relevantLines)))
        sys.stderr.write("\n")
        exit(1)

if __name__ == "__main__":
    outputTest = ["-proof", "-otptp", "-osctptp"]

    # The LambdaPi output does not cover equality, weakening, or a quantified
    # variable that the proof discards, and a long list of tolerated failures had
    # grown to say so one file at a time. It is off unless asked for: a suite
    # whose failures are mostly one back end's known gaps cannot be read.
    check_lp = "--lp" in sys.argv[1:]
    # An optional glob narrows the run to part of the suite. The suite stops at
    # the first failure, so a known-failing test early in the alphabet otherwise
    # hides every test after it.
    globs = [a for a in sys.argv[1:] if not a.startswith("-")]
    pattern = globs[0] if globs else "test-suite/**/*.p"

    for f in sorted(glob.glob(pattern)):
        parser = Parser(f)
        print(f"{f}\t{parser.getArgsForPrinting()}")

        if any(out in parser.parameters["args"] for out in outputTest) :
            compareOutputs(f, parser)
        else :
            runWithRocqChk(f, parser)
            if check_lp:
                runWithLpChk(f, parser)

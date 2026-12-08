% args: -dmt
% result: VALID
% timeout: 10

fof(q_def, axiom, ! [X] : (p(X) <=> (q(X) & s(X)))).
fof(r_def, axiom, ! [Y] : (p(Y) <=> (r(Y) & s(Y)))).
fof(p_a, axiom, p(a)).
fof(r_a, conjecture, r(a)).

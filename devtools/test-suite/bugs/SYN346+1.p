% result: VALID
%
% Bug Rocq output
% Bug TR output because of dummy skolem symbol/FV
%
% The verdict is right and comes in a fraction of a second; what this file
% witnesses is the proof output, where a Skolem symbol carries metavariables the
% branch does not justify. The deep-embedded checker rejects it with "is not a
% valid Skolem symbol in the context". SYN361+1 fails the same way on the whole
% SYN domain, and it is the only proof of the 193 printable ones that Rocq
% refuses, so this file is the small case of the one remaining defect of the
% TableauxRocq output.
%--------------------------------------------------------------------------
% File     : SYN346+1 : TPTP v9.2.1. Released v2.0.0.
% Domain   : Syntactic
% Problem  : Church problem 46.17 (2)
% Version  : Especial.
% English  :

% Refs     : [Chu56] Church (1956), Introduction to Mathematical Logic I
% Source   : [Chu56]
% Names    : 46.17 (2) [Chu56]

% Status   : Theorem
% Rating   : 0.00 v5.3.0, 0.09 v5.2.0, 0.00 v4.0.1, 0.05 v3.7.0, 0.00 v3.2.0, 0.22 v3.1.0, 0.00 v2.5.0, 0.33 v2.4.0, 0.33 v2.2.1, 0.00 v2.1.0
% Syntax   : Number of formulae    :    1 (   0 unt;   0 def)
%            Number of atoms       :    6 (   0 equ)
%            Maximal formula atoms :    6 (   6 avg)
%            Number of connectives :    5 (   0   ~;   1   |;   2   &)
%                                         (   0 <=>;   2  =>;   0  <=;   0 <~>)
%            Maximal formula depth :   11 (  11 avg)
%            Maximal term depth    :    1 (   1 avg)
%            Number of predicates  :    1 (   1 usr;   0 prp; 2-2 aty)
%            Number of functors    :    0 (   0 usr;   0 con; --- aty)
%            Number of variables   :    6 (   4   !;   2   ?)
% SPC      : FOF_THM_RFO_NEQ

% Comments : X1 does not occur, but that's how it is in the book.
%--------------------------------------------------------------------------
fof(church_46_17_2,conjecture,
    ! [X1,X2] :
    ? [Y1,Y2] :
    ! [Z1,Z2] :
      ( big_f(X2,Z1)
     => ( big_f(Y1,Z2)
       => ( ( big_f(Y1,Z1)
            & big_f(Y2,Z1) )
          | ( big_f(X2,Z2)
            & big_f(Y2,Z2) ) ) ) ) ).

%--------------------------------------------------------------------------

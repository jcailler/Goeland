% args: -dmt
% result: VALID
% timeout: 10

fof(p_def, axiom, ! [X] : (p(X) <=> (q(X) & r(X)))).
fof(qr_a, axiom, q(a) & r(a)).
fof(p_a, conjecture, p(a)).

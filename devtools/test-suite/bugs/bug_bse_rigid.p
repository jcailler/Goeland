% args: -one_step
% result: NOT VALID

fof(a1, axiom,
    ! [X] : g(X) = h(X) ).

fof(a2, axiom,
    p(g(a)) ).

fof(c1, conjecture,
    p(h(b)) ).

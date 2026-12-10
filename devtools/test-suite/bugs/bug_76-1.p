% args: -one_step -l 4
% result: NOT VALID
fof(two_elements, axiom,
    a != b ).

fof(a_left, axiom,
    ? [W] : left(W) ).

fof(a_right, axiom,
    ? [X] : right(X) ).

fof(left_has_no_goal, axiom,
    ! [U] : ( left(U) => ~ goal(U) ) ).

fof(right_is_rightbis, axiom,
    ! [U] : ( right(U) => rightbis(U) ) ).

fof(rightbis_is_rightbisbis, axiom,
    ! [U] : ( rightbis(U) => rightbisbis(U) ) ).

fof(rightbisbis_has_goal, axiom,
    ! [U] : ( rightbisbis(U) => goal(U) ) ).

fof(no_left_and_right, conjecture,
    ~ ? [W, X] : ( left(W) & right(X) ) ).

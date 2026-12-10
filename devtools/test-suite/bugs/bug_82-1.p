% result: VALID

fof(pel24_1,axiom,
    ~ ? [X] :
        ( big_s(X)
        & big_q(X) ) ).

fof(pel24_2,axiom,
    ! [X] :
      ( big_p(X)
     => ( big_q(X)
        | big_r(X) ) ) ).

fof(pel24_3,axiom,
    ( ~ ? [X] : big_p(X)
   => ? [Y] : big_q(Y) ) ).

fof(pel24_4,axiom,
    ! [X] :
      ( ( big_q(X)
        | big_r(X) )
     => big_s(X) ) ).

fof(pel24,conjecture,
    ? [X] :
      ( big_p(X)
      & big_r(X) ) ).


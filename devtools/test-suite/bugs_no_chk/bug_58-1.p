% args: -flatten
% timeout: 60
% result: VALID
fof(nc6,conjecture,
    ( ? [A] :
        ( g_false_only(a,A)
        & ? [B] : g_false_only(A,B) )
    | ? [A] :
      ! [B] : g_true_only(A,B)
    | ( ? [A] :
          ( ( g_both(a,A)
            | ( ? [B] : g_both(A,B)
              & ~ ? [B] : g_false_only(A,B) ) )
          & ~ g_true_only(a,A)
          & ~ ! [B] : g_true_only(A,B) )
      & ~ ? [A] :
            ( g_false_only(a,A)
            & ? [B] : g_false_only(A,B) )
      & ? [A] :
          ( ? [B] : g_both(A,B)
          & ~ ? [B] : g_false_only(A,B) )
      & ~ ? [A] :
          ! [B] : g_true_only(A,B) ) ) ).

fof(true_only_g,axiom,
    ! [X_2,X_1] :
      ( g_true_only(X_2,X_1)
    <=> ( g_true(X_2,X_1)
        & ~ g_false(X_2,X_1) ) ) ).

fof(both_g,axiom,
    ! [X_2,X_1] :
      ( g_both(X_2,X_1)
    <=> ( g_true(X_2,X_1)
        & g_false(X_2,X_1) ) ) ).

fof(false_only_g,axiom,
    ! [X_2,X_1] :
      ( g_false_only(X_2,X_1)
    <=> ( g_false(X_2,X_1)
        & ~ g_true(X_2,X_1) ) ) ).

fof(exhaustion_g,axiom,
    ! [X_2,X_1] :
      ( g_true_only(X_2,X_1)
      | g_both(X_2,X_1)
      | g_false_only(X_2,X_1) ) ).

%------------------------------------------------------------------------------

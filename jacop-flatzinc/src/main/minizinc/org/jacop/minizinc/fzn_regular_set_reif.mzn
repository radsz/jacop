%-----------------------------------------------------------------------------%
% Reified regular over the input set S (also the form the DFA regular with enum
% states and values takes). jacop_regular_set has no reified version, so the
% states are given by a total function of x, constrained at the root: state 0
% fails for good, a value outside S leads to it, and b holds iff the last state
% is accepting.
%-----------------------------------------------------------------------------%
predicate fzn_regular_set_reif(array[int] of var int: x, int: Q, set of int: S,
                               array[int,int] of int: d, int: q0, set of int: F,
                               var bool: b) =
    if length(x) = 0 then
      b <-> q0 in F
    else
      let {
        int: m = min(index_set(x));
        int: n = max(index_set(x)) + 1;
        array[int, int] of int: t =
          array2d(1..(Q + 1) * card(S), 1..3,
                  [ [q, v, if q = 0 then 0 else d[q, v] endif][k] | q in 0..Q, v in S, k in 1..3 ]);
        array[m..n] of var 0..Q: a;
        constraint a[m] = q0;
        constraint forall (i in index_set(x)) (
          let {
            var bool: in_s = x[i] in S;
            var S: y;
            var 0..Q: s;
          } in
          (in_s -> y = x[i]) /\ (not in_s -> y = min(S)) /\
          table([a[i], y, s], t) /\ a[i + 1] = s * bool2int(in_s)
        );
      } in
      b <-> a[n] in F
    endif;

%-----------------------------------------------------------------------------%
% Reified sliding_sum: b holds iff in each subsequence vs[i], ..., vs[i + seq - 1]
% the sum of the values belongs to the interval [low, up]. The standard
% predicate reads b <-> only into the window condition: its /\ binds tighter, so
% the definition of the partial sums S was a side of the equivalence and S could
% be chosen to make b anything. It also takes min(index_set(vs)), undefined
% (false) for an empty array.
%-----------------------------------------------------------------------------%
predicate fzn_sliding_sum_reif(int: low, int: up, int: seq, array[int] of var int: vs,
                               var bool: b) =
    if length(vs) = 0 then
      b
    else
      let {
        int: lx = min(index_set(vs));
        int: ux = max(index_set(vs));
        array[lx - 1..ux] of var int: S;
      } in
      S[lx - 1] = 0 /\
      forall (i in lx..ux) (S[i] = vs[i] + S[i - 1]) /\
      (b <-> forall (i in lx - 1..ux - seq) (S[i] <= S[i + seq] - low /\ S[i + seq] <= S[i] + up))
    endif;

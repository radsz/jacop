%-----------------------------------------------------------------------------%
% Requires that in each subsequence vs[i], ..., vs[i + seq - 1] the sum of the
% values belongs to the interval [low, up]. The standard decomposition (the CS
% encoding of Brand, Narodytska, Quimper, Stuckey and Walsh, CP 2007) takes
% min(index_set(vs)), which is undefined (false) for an empty array, which has
% no subsequence.
%-----------------------------------------------------------------------------%
predicate fzn_sliding_sum(int: low, int: up, int: seq, array[int] of var int: vs) =
    if length(vs) = 0 then
      true
    else
      let {
        int: lx = min(index_set(vs));
        int: ux = max(index_set(vs));
        array[lx - 1..ux] of var int: S;
      } in
      S[lx - 1] = 0 /\
      forall (i in lx..ux) (S[i] = vs[i] + S[i - 1]) /\
      forall (i in lx - 1..ux - seq) (S[i] <= S[i + seq] - low /\ S[i + seq] <= S[i] + up)
    endif;

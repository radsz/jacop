%-----------------------------------------------------------------------------%
% Reified span: b holds iff (s0, d0) spans the present tasks (s[i], d[i]), and
% s0 is absent with d0 = 0 when every task is absent. The standard reified
% predicate takes min(s) and max(...), which are not absent when every task is
% absent, so b was false there while the positive span holds, and they are
% undefined for no task.
%-----------------------------------------------------------------------------%
predicate jacop_spans(var opt int: s0, var int: d0,
                      array[int] of var opt int: s,
                      array[int] of var int: d) =
    (occurs(s0) <-> exists (i in index_set(s)) (occurs(s[i]))) /\
    (absent(s0) -> d0 = 0) /\
    (occurs(s0) ->
       forall (i in index_set(s)) (occurs(s[i]) ->
         deopt(s0) <= deopt(s[i]) /\ deopt(s[i]) + d[i] <= deopt(s0) + d0) /\
       exists (i in index_set(s)) (occurs(s[i]) /\ deopt(s[i]) = deopt(s0)) /\
       exists (i in index_set(s)) (occurs(s[i]) /\ deopt(s[i]) + d[i] = deopt(s0) + d0));

predicate fzn_span_reif(var opt int: s0, var int: d0,
                        array[int] of var opt int: s,
                        array[int] of var int: d,
                        var bool: b) =
    b <-> jacop_spans(s0, d0, s, d);

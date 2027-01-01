%-----------------------------------------------------------------------------%
% Reified alternative: b holds iff exactly one task is present when s0 is, none
% when s0 is absent, and (s0, d0) spans the present task. See fzn_span_reif for
% why the standard reified decomposition is not used.
%-----------------------------------------------------------------------------%
include "fzn_span_reif.mzn";

predicate fzn_alternative_reif(var opt int: s0, var int: d0,
                               array[int] of var opt int: s,
                               array[int] of var int: d,
                               var bool: b) =
    b <-> (sum (i in index_set(s)) (occurs(s[i])) = occurs(s0) /\ jacop_spans(s0, d0, s, d));

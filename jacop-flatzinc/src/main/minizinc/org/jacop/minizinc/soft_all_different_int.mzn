% JaCoP posts this predicate as a global constraint that has no reified form: used in a
% reified or negated context, MiniZinc stops with "... is used in a reified context but no
% reified version is available".
%-----------------------------------------------------------------------------%
% Constrains the array of objects 'x' to be all different with a
% tolerance defined by d. Violation measure is based on number of
% violated constraint used in the decomposition when useDec=true and
% is based on number of violated assignment to variables if
% useDec=false.
% -----------------------------------------------------------------------------%
predicate soft_all_different_int(array[int] of var int: x, var int: d, bool: useDec) =
	  jacop_softalldiff(x, d, useDec);

%    = forall(i,j in index_set(x) where i < j) ( x[i] != x[j] );

predicate jacop_softalldiff(array[int] of var int: x, var int: d, bool: useDec);
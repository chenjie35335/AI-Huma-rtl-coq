From Huma Require Import HumaDutCsrNormalSkip2 HumaDutCsrPathSkip.
From Coq Require Import ZArith.
Local Open Scope Z_scope.
Module CsrPathSkip2.
Import CsrNormalSkip2 CsrPathSkip.
Lemma through0 : through 67998 70984 67866 70853.
Proof. exact CsrNormalSkip2.wide0. Qed.
Lemma through10 : through 67866 70853 67752 70739.
Proof. exact CsrNormalSkip2.wide10. Qed.
Lemma through20 : through 67752 70739 67620 70609.
Proof. exact CsrNormalSkip2.wide20. Qed.
Lemma through30 : through 67620 70609 67506 70494.
Proof. exact CsrNormalSkip2.wide30. Qed.
Lemma through40 : through 67506 70494 67374 70363.
Proof. exact CsrNormalSkip2.wide40. Qed.
Lemma through50 : through 67374 70363 67335 70324.
Proof. exact CsrNormalSkip2.wide50. Qed.
End CsrPathSkip2.

From Huma Require Import HumaDutCsrNormalSkip1 HumaDutCsrPathSkip.
From Coq Require Import ZArith.
Local Open Scope Z_scope.
Module CsrPathSkip1.
Import CsrNormalSkip1 CsrPathSkip.
Lemma through0 : through 68643 71631 68529 71500.
Proof. exact CsrNormalSkip1.wide0. Qed.
Lemma through10 : through 68529 71500 68397 71385.
Proof. exact CsrNormalSkip1.wide10. Qed.
Lemma through20 : through 68397 71385 68283 71254.
Proof. exact CsrNormalSkip1.wide20. Qed.
Lemma through30 : through 68283 71254 68151 71139.
Proof. exact CsrNormalSkip1.wide30. Qed.
Lemma through40 : through 68151 71139 68037 71008.
Proof. exact CsrNormalSkip1.wide40. Qed.
Lemma through50 : through 68037 71008 67998 70984.
Proof. exact CsrNormalSkip1.wide50. Qed.
End CsrPathSkip1.

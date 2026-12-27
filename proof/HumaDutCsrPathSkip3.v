From Huma Require Import HumaDutCsrNormalSkip3 HumaDutCsrPathSkip.
From Coq Require Import ZArith.
Local Open Scope Z_scope.
Module CsrPathSkip3.
Import CsrNormalSkip3 CsrPathSkip.
Lemma through0 : through 67335 70324 67220 70209.
Proof. exact CsrNormalSkip3.wide0. Qed.
Lemma through10 : through 67220 70209 67089 70078.
Proof. exact CsrNormalSkip3.wide10. Qed.
Lemma through20 : through 67089 70078 66974 69963.
Proof. exact CsrNormalSkip3.wide20. Qed.
Lemma through30 : through 66974 69963 66842 69832.
Proof. exact CsrNormalSkip3.wide30. Qed.
Lemma through40 : through 66842 69832 66728 69717.
Proof. exact CsrNormalSkip3.wide40. Qed.
Lemma through50 : through 66728 69717 66702 69689.
Proof. exact CsrNormalSkip3.wide50. Qed.
End CsrPathSkip3.

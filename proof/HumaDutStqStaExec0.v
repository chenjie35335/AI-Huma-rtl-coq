From Huma Require Import HumaDutStqStaStage.
Import StqStaStage.
Lemma checked_sta0 : cert p0.
Proof. vm_compute. repeat constructor;discriminate. Qed.

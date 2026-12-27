From Huma Require Import HumaDutStqStaStage.
Import StqStaStage.
Lemma checked_sta1 : cert p1.
Proof. vm_compute. repeat constructor;discriminate. Qed.

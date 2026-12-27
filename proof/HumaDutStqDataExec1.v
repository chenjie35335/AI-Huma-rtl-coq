From Huma Require Import HumaDutStqDataStage.
Import StqDataStage.
Lemma checked_exec1 : cert p1.
Proof. vm_compute. repeat constructor;discriminate. Qed.

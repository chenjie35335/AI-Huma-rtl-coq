From Huma Require Import HumaDutStqDataStage.
Import StqDataStage.
Lemma checked_exec0 : cert p0.
Proof. vm_compute. repeat constructor;discriminate. Qed.

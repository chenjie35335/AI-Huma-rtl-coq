From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepLdIqStage.

From Huma Require Import HumaDutStqFastTypeQBClear HumaDutExLoadBits.
Module NpcDeepLdIqTagBits.
Import ReadZero NpcDeepLdIqStage StqFastTypeQBClear.
Definition gate a:=VExprBinOp VBinBAnd (tap_expr 32 a) (node 53181).
Definition deps i:=t (NpcDeepLdIqStage.source (cell i)) 165 38.
Definition check f i:=GprPermitFast.drives_b f (flags32 (cell i)) 32 (gate (deps i)).
Lemma cert : let f:=WbRobMask.cache [765]%nat in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<64)%nat -> drives (flags32 (cell i)) 32 (gate (deps i)).
Proof.
 intros I. exact (GprPositiveMask.extract _ _ _ _ (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia)))).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma inverted k : 0<=k<32 -> Z.testbit (word st 53181) k=negb (cleared st k).
Proof.
 intro I.
 pose proof (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto)) as A.
 exact (ExLoadBits.drive d st H (ReadZero.L 53181 5 881) 32
  (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) ltac:(vm_compute;reflexivity)
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ A))) k I).
Qed.
Lemma masked x l k : proper 32 x -> drives l 32 (gate x) -> 0<=k<32 ->
 Z.testbit (word st (id l)) k=Z.testbit (pick st 32 x) k && negb (cleared st k).
Proof.
 intros P D K. rewrite <-inverted by lia.
 exact (ExLoadBits.drive d st H l 32 (gate x) _ ltac:(lia) D
   (ExLoadBits.conjunction d st 32 _ _ _ _
      (ExLoadBits.from_good _ _ _ _ _ (good_tap d st H 32 x ltac:(lia) P))
      (ExLoadBits.from_good d st 32 (node 53181) _ (PhysicalPc.get d st H 53181 32 5 881 ltac:(vm_compute;auto)))) k K).
Qed.
End Circuit.
End NpcDeepLdIqTagBits.

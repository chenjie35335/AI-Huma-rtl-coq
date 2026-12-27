From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.

From Huma Require Import HumaDutShiftCheck.

From Huma Require Import HumaDutExLoadAgPath HumaDutExLoadAgSelect HumaDutStq
 HumaDutPipelineL1Unique HumaDutReclaim HumaDutPc.

From Huma Require Import HumaDutPipelineAgMask.
Module PipelineAgSeen.
Import ExLoadAgPath PipelineAgMask.
Definition member i q:=let r:=route q in
 match i with O=>s3 r | S O=>s2 r | S(S O)=>s1 r | _=>s0 r end.
Lemma hit_at d st i n:observed d st -> (i<4)%nat -> (n<64)%nat ->
 Z.testbit (ArbBus.val st (pack n)) (Z.of_nat i)=ExLoadAgSelect.win st (member i (Z.of_nat n)).
Proof.
 intros H I N. rewrite <-Reclaim.extract by lia.
 set (p:=hit (member i (Z.of_nat n))).
 assert (F:ArbBus.field (pack n) (Z.of_nat i) 1 = Some (Some (Tap (Stq.id p) 1 None (Stq.pg p) (Stq.ix p))))
  by (do 4 (destruct i;[reflexivity|]);lia).
 pose proof (ArbBus.slice d st (pack n) (Z.of_nat i) 1 _ H (ok n N) ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat i+1<=4);lia) F) as Y.
 change ((StqWrite.cut (ArbBus.val st (pack n)) (Z.of_nat i) 1=?1)=ExLoadAgSelect.win st (member i (Z.of_nat n))).
 rewrite Y. reflexivity.
Qed.
Section Proofs.
Variables d st:State.
Hypothesis H:observed d st.
Lemma gate k:(k<63)%nat ->
 drives (source k) 4 (VExprBinOp VBinBOr (previous k) (bits4 (route (Z.of_nat (S k))))).
Proof. intro K. exact (ShiftCheck.drive_ok _ _ _ _ (proj1 (forallb_forall _ _) certified k ltac:(apply in_seq;lia))). Qed.
Lemma entry k:(k<64)%nat -> Select.good d st 4 (previous k)
   (match k with O=>ArbBus.val st (pack O)|S n=>word st (id (source n)) end).
Proof.
 intro K. destruct k as [|n];[exact (ArbBus.evaluate _ _ _ H (ok _ K))|].
 exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (gate n ltac:(lia)))).
Qed.
Lemma seen k i:(k<64)%nat -> (i<4)%nat ->
 Z.testbit (match k with O=>ArbBus.val st (pack O)|S n=>word st (id (source n)) end) (Z.of_nat i)=true ->
 exists q,0<=q<64 /\ ExLoadAgSelect.win st (member i q)=true.
Proof.
 revert i. induction k as [|k IH];intros i K I B.
 - exists (Z.of_nat O);split;[lia|]. rewrite <- (hit_at d st i O H I ltac:(lia));exact B.
 - pose proof (gate k ltac:(lia)) as T.
   pose proof (merged _ _ _ _ _ _ _ H T (entry k ltac:(lia)) (ArbBus.evaluate _ _ _ H (ok _ K))) as [_ R].
   rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ T) R),Z.mod_pow2_bits_low,Z.lor_spec in B by lia.
   apply orb_true_iff in B as [X|X];[exact (IH i ltac:(lia) I X)|].
   exists (Z.of_nat (S k));split;[lia|]. rewrite <- (hit_at d st i (S k) H I K);exact X.
Qed.
Theorem any i:(i<4)%nat -> PipelineL1Unique.ag st i ->
 exists q,0<=q<64 /\ ExLoadAgSelect.win st (member i q)=true.
Proof.
 intros I G. unfold PipelineL1Unique.ag,StqWrite.cut in G. apply Z.eqb_eq in G.
 rewrite Reclaim.extract in G by lia. exact (seen 63%nat i ltac:(lia) I G).
Qed.
End Proofs.
End PipelineAgSeen.

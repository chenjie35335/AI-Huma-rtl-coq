From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.

From Huma Require Import HumaDutExMulResult HumaDutExMulCapture HumaDutCapture.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQBHeldMaskEdge
 HumaDutStqFastTypeQBClear HumaDutNpcDeepLdIqTagBits HumaDutPipelineWakeMulProtected
 HumaDutNpcDeepMaskBase HumaDutPc HumaDutTrace HumaDutEdge HumaDutStqWrite HumaDutGprIqLayout.
Module PipelineWakeMulMask.
Import ExMulResult StatusBits ExMulCapture.
Lemma projected x y : field (packed x y) 79 32=field x 1 32.
Proof.
  unfold packed. repeat split; apply field_ext;try lia;try (apply range_field;lia);
    intros i I; rewrite part_bit by lia;
    match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
      [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia end;
    rewrite !field_bit by lia;f_equal;lia.
Qed.
Lemma latch st after k a b x :
 PrfEdge.timing st after -> bank k a b -> Capture.ff 32 (direct x 32)   (ReadZero.t k 158 79) ->
 word after (id x)=field (word st (id a)) 1 32.
Proof.
  intros (d & f & H & _ & R & J & U) (A & B & L & D) X.
  pose proof (good_tap _ _ H 79 _ ltac:(lia) A) as [_ V].
  pose proof (good_tap _ _ H 79 _ ltac:(lia) B) as [_ Q].
  pose proof (join_value d st 79 79 _ _ _ _ ltac:(lia) ltac:(lia) V Q) as T.
  pose proof (masked_value d st H k 158 _ true _ D ltac:(lia)
    (StatusBits.bound _ _ 79 79 ltac:(lia) ltac:(lia)) R T) as K.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in K.
  assert (M:word st (id k) = packed (word st (id a)) (word st (id b))).
  { unfold word at 1. rewrite K. reflexivity. }

 pose proof (Capture.capture _ _ _ J U _ _ _ X) as AX.
 change (word after (id x) = field (word st (id k)) 79 32) in AX.
 rewrite AX,M. apply projected.
Qed.
Import StqFastTypeQBHeldMaskPort.
Definition lane (b:bool):=if b then 2%nat else O.
Definition data (b:bool):=if b then L 52826 23 733 else L 52739 23 728.
Definition mid (b:bool):=if b then L 236762 849 790 else L 236240 849 268.
Definition good st k:=flag st 236994=true -> Z.land (word st k) (word st 165934)=0.
Lemma mask d st k : observed d st ->
 (forall h,0<=h<32 -> flag st 236994=true -> h=word st 236989 -> Z.testbit k h=true -> False) -> flag st 236994=true -> Z.land k (word st 165934)=0.
Proof.
 intros H D B. rewrite (NpcDeepMaskBase.decode _ _ H).
 pose proof (proj1 (PhysicalPc.get _ _ H 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
 apply Z.bits_inj. intro h. rewrite Z.land_spec,Z.bits_0.
 destruct (Z.eq_dec h (word st 236989)) as [->|G].
 2:{ rewrite Z.pow2_bits_false by lia. apply andb_false_r. }
 apply not_true_iff_false. rewrite andb_true_iff. intros [Hit _]. exact (D _ Bound B eq_refl Hit).
Qed.
Theorem valid init env s p b :
 DutTrace.legal init env s (S(S p)) -> DutTrace.signal (env p) reset_n_id 1 1 ->
 flag (fst(s p)) (fire (lane b))=true ->
 PipelineWakeMulProtected.protected s p (lane b) ->
 good (fst(s(S p))) (deps (lane b)) /\ (flag (fst(s(S(S p)))) 236994=true -> Z.land (word (fst(s(S p))) (id (data b))) (word (fst(s(S(S p)))) 165934)=0).
Proof.
 intros L R F P.
 pose proof (PrfEdge.running _ _ _ _ (DutEdge.previous _ _ _ _ L) R) as T.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (all (lane b) ltac:(destruct b;cbn [lane];lia)) as (c&a&r&t&x&m&y&_&_&Fire&_&_&X&D&Q&E&_).
 assert (Read:forall h,0<=h<32 -> Z.testbit (word (fst(s(S p))) (deps (lane b))) h=
    Z.testbit (StqWrite.cut (word (fst(s p)) (GprIqLayout.arg (lane b))) 38 32) h && negb (StqFastTypeQBClear.cleared (fst(s p)) h)).
 { intros h Range. pose proof (StqFastTypeQBHeldMaskEdge.latched _ _ _ _ _ _ T D Q _ _ _ E Range) as B.
   rewrite X,Fire,F in B. exact B. }
 assert (M:forall h,0<=h<32 -> Z.testbit (word (fst(s(S p))) (id (data b))) h=
   Z.testbit (word (fst(s(S p))) (deps (lane b))) h && negb (StqFastTypeQBClear.cleared (fst(s(S p))) h)).
 { intros h Range. replace (deps (lane b)) with (id (mid b)) by (destruct b;reflexivity).
   exact (NpcDeepLdIqTagBits.masked _ _ H (direct (mid b) 32) (data b) h
     ltac:(destruct b;vm_compute;repeat constructor;discriminate) ltac:(destruct b;vm_compute;reflexivity) Range). }
 destruct (Frame.at_edge _ _ _ _ L) as [e J0]. split;[refine (mask _ _ _ H _)|refine (mask _ _ _ J0 _)];intros h Range B Eq Hit;subst h.
 - rewrite (Read _ Range),andb_true_iff,negb_true_iff in Hit.
   destruct (P (S p) ltac:(lia) B (proj1 Hit)) as (j&J&G).
   replace j with p in G by lia. rewrite (proj2 Hit) in G. discriminate.
 - rewrite (M _ Range),(Read _ Range),andb_true_iff,andb_true_iff,!negb_true_iff in Hit.
   destruct (P (S(S p)) ltac:(lia) B (proj1 (proj1 Hit))) as (j&J&G).
   destruct (Nat.eq_dec j p) as [->|];[rewrite (proj2 (proj1 Hit)) in G|replace j with (S p) in G by lia;rewrite (proj2 Hit) in G]; discriminate.
Qed.
End PipelineWakeMulMask.

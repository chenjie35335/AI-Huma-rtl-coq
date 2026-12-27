From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutExDiv.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobCommit.

From Huma Require Import HumaDutPipelineWakeDivIssue HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDivMask HumaDutNpcDeepLdIqDeny
 HumaDutNpcDeepLifeWait HumaDutPipelineWakeBits.
From Huma Require Import HumaDutPipelineWakeHold HumaDutPipelineWakeRun HumaDutPipelineWakeDivAge
 HumaDutPipelineWakeDivEdge.
From Huma Require Import HumaDutPipelineWakeClear HumaDutPipelineWakeComb.
Module PipelineWakeAdvance.
Import PipelineWakeInput ExDiv ExDivSign NpcDeepLdIqDeny WbRobRetained.
Section History.
Variables init:State.
Variable env:nat->State.
Variable s:nat->IFF.
Variables p k:nat.
Variables b r:bool.
Hypothesis L:DutTrace.legal init env s k.
Hypothesis T:k=(p+16)%nat.
Hypothesis H:PipelineWakeDivAge.history env s r k p (unit b).
Lemma start :
 sel (fst(s(S p))) (accept (lane b))=true /\
 snd (fst (PipelineWakeInput.result (fst(s(S p))) b))=PipelineWakeDivIssue.dest (fst(s p)) (unit b) /\
 snd (PipelineWakeInput.result (fst(s(S p))) b)=true.
Proof.
 destruct H as [P [A G]].
 destruct (G p ltac:(lia)) as [Y [_ [_ Z]]].
 destruct (G (S p) ltac:(lia)) as [_ [F [K _]]].
 pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as Q.
 pose proof (PrfEdge.running _ _ _ _ Q (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ Q) Y)) as U.
 refine (PipelineWakeComb.enter _ _ _ _ _ Q U A F _).
 rewrite (proj2 (Nat.eqb_neq (S p) p) ltac:(lia)) in K.
 destruct (Frame.at_edge _ _ _ _ Q) as [d J].
 assert (Eq:forall i,0<=i<32 -> Z.testbit (NpcDeepLdIqDivMask.initial_mask (fst(s(S p))) b) i=
    Z.testbit (PipelineWakeDivEdge.mask (fst(s(S p))) r) i).
 { intros i I. rewrite (PipelineWakeBits.slot _ _ b i U I),(proj1 (loaded _ _ _ U A)),(Z i I),Nat.eqb_refl. reflexivity. }
 rewrite (PipelineWakeHold.agrees _ _ _ _ J Eq). exact K.
Qed.
Lemma alive : forall j,(S p<j<k)%nat ->
 sel (fst(s j)) (kill (lane b))=false.
Proof.
 pose proof (proj1 start) as Accepted.
 destruct H as [P [A G]].
 intro j. induction j as [j IH] using lt_wf_ind. intro J.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [d D].
 destruct (G j ltac:(lia)) as [_ [F [K _]]].
 rewrite (proj2 (Nat.eqb_neq j p) ltac:(lia)) in K.
 apply (PipelineWakeClear.permitted d _ D b F).
 assert (Eq:forall q,(S p<q<=j)%nat ->
  forall h,0<=h<32 -> Z.testbit (NpcDeepLdIqDivMask.bits (fst(s q)) b) h=
    Z.testbit (PipelineWakeDivEdge.mask (fst(s q)) r) h).
 { intro q. induction q as [|q Rec];[lia|]. intros Q h B.
   destruct (G q ltac:(lia)) as [R [_ [_ Z]]].
   pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq.
   pose proof (WbRobCommit.running _ _ _ _ Lq (NpcDeepLifeWait.power _ _ _ _ Lq R)) as W.
   rewrite (PipelineWakeBits.step _ _ _ _ _ h (prefix _ _ _ _ (S q) L ltac:(lia)) B W),(Z h B),
     (proj2 (Nat.eqb_neq q p) ltac:(lia)).
   destruct (Nat.eq_dec q (S p)) as [->|Other].
   - unfold sel in Accepted. rewrite Accepted.
     destruct (G p ltac:(lia)) as [Y [_ [_ Z0]]].
     pose proof (PrfEdge.running _ _ _ _ Lq (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ Lq) Y)) as U.
     rewrite (PipelineWakeBits.slot _ _ b h U B),(proj1 (loaded _ _ _ U A)),(Z0 h B),Nat.eqb_refl. reflexivity.
   - destruct (PipelineWakeRun.loop _ _ _ q (S p) b Lq ltac:(lia) Accepted
       ltac:(intros t _Y;exact (proj1 (G t ltac:(lia)))) ltac:(intros;apply IH;lia)) as [Busy _].
     destruct (Frame.at_edge _ _ _ _ Lq) as [e E].
     pose proof (proj1 (PipelineWakeComb.control _ _ _ E (checked b))) as C.
     rewrite Busy,(IH q ltac:(lia) ltac:(lia)),andb_false_r in C.
     unfold sel in C. rewrite C,(Rec ltac:(lia) h B). reflexivity. }
 unfold NpcDeepLdIqDivMask.bits in Eq. rewrite (PipelineWakeHold.agrees _ _ _ _ D (Eq j ltac:(lia))). exact K.
Qed.
End History.
End PipelineWakeAdvance.

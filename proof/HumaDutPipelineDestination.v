From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutSlots HumaDutPriority HumaDutEdge HumaDutMatchReplay
 HumaDutGprOrigin HumaDutGprOriginCommit HumaDutGprCommit HumaDutCsrIrq HumaDutLdEnable
 HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutSharedIssue HumaDutPipelineBranch
 HumaDutNpcDeepVector HumaDutNpcDeepRaw HumaDutSqNextReplay HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineJump.
From Huma Require Import HumaDutGprLastOp HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutPrf
 HumaDutStqFastTypeLink HumaDutStateNextSource HumaDutStateNextInput HumaDutStqWrite
 HumaDutWbRobRetained HumaDutRobDonePort HumaDutCsrPathIqMoveType.
From Huma Require Import HumaDutCsrPathFlow HumaDutMatchDecodeBus HumaDutPipelineDut
 HumaDutRobFlags HumaDutMatchRobPath HumaDutCsrPathFreeRetire HumaDutCsrPathGpr.
Module PipelineDestination.
Import PipelineDut MatchDecodeBus WbRobNonzero.
Lemma ordinary_kind init env s t m :
 DutTrace.legal init env s t -> (m<8)%nat ->
 StqWrite.cut (WbRobOrdinary.packet s t m) 109 5<>3 ->
 StqWrite.cut (WbRobOrdinary.packet s t m) 132 1=0.
Proof.
 intros L I. change (CsrPathFlow.wb CsrPathFlow.Kind (fst(s t)) m<>3 ->
 snd (StateNextInput.packet (fst(s t)) m)=0).
 pipeline_stage t L k Prev take_rename.
 rewrite (CsrPathFlow.dispatch _ _ _ _ _ _ L I),(StateNextSource.update _ _ _ _ _ L I).
 assert (Reset: (0:Z)<>3 -> snd ((0,0):Z*Z)=0) by reflexivity.
 pipeline_cases Prev t Hold Reset.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (StateNextInput.elim (fst(s(S t))) m) eqn:El;[|reflexivity].
   intro N. exact (False_rect _ (N (CsrPathIqMoveType.add _ _ H _ I El))).
 - rewrite (CsrPathFlow.latchR _ _ _ _ _ _ L I),(StateNextSource.hold _ _ _ _ _ L I).
   exact (Hold eq_refl).
Qed.
Section Jump.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Hypothesis J:PipelineJump.legal x.
Lemma jump_kind t m :
 allocated_lane s j (RobPhysical.index old i) t m -> GprOrigin.source s j i<>0 /\
 (StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=1 \/
  StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=2).
Proof.
 intro B. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&Q&_).
 destruct (proj1 B) as [R _].
 assert (K:NpcDeepVector.legal (x mod 128)) by (destruct J as [J0|[J0 _]];unfold NpcDeepVector.legal;auto).
 pose proof (proj1 (PipelineBranch.classify _ _ _ _ L E N T K)) as Ty. fold i in Ty.
 rewrite (proj1 (SqNextReplay.event _ _ _ _ i L E)) in Ty.
 assert (Src:GprOrigin.source s j i<>0).
 { pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E
    (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as W.
   fold x in W. intro X. rewrite X in W. rewrite W in K.
   destruct K as [K0|[K0|K0]];discriminate. }
 assert (Kind:StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=1 \/
              StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=2).
 { pose proof (GprLastOp.allocated _ _ _ _ _ _ _ P (proj1 (RobPort.coordinates _ _ Q I)) B Src) as H.
   assert (G:forall u, DutTrace.legal init env s u -> (0<u)%nat ->
     fst (SqNextReplay.selected s u i)=StqFastTypeLink.kind (GprOrigin.source s u i)).
   { intros [|u] D0 U0;[lia|]. exact (StqFastTypeLink.selected _ _ _ _ i D0 I). }
   rewrite (G j P ltac:(lia)) in Ty.
   change (GprOrigin.source s j i=WbRobOrdinary.packet s t m) in H. rewrite H in Ty.
   change (StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=NpcDeepRaw.classify (x mod 128)) in Ty.
   rewrite Ty. destruct J as [J0|[J0 _]];rewrite J0;[left|right];reflexivity. }
 exact (conj Src Kind).
Qed.
Lemma ordinary t m :
 allocated_lane s j (RobPhysical.index old i) t m -> WbRobOrdinary.ordinary s t m.
Proof.
 intro B. pose proof (proj2 (jump_kind _ _ B)) as Kind.
 pose proof (proj1 (proj1 (proj2 B))) as M.
 pose proof (proj1 (proj1 B)) as R.
 pose proof (WbRobRetained.prefix _ _ _ _ t (DutEdge.previous _ _ _ _ L) ltac:(lia)) as D.
 split.
 - destruct Kind as [K0|K0];rewrite K0;repeat split;reflexivity.
 - apply (ordinary_kind _ _ _ _ _ D M). lia.
Qed.
Theorem nonzero : bitSlice x 7 12<>0 ->
 CsrPathSnapAllow.allowed env s j (RobPhysical.index old i) -> Prf.preg old i<>0.
Proof.
 intros NZ G. pose proof (DutEdge.previous _ _ _ _ L) as P.
 refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E _ (fun t m B=>proj2 (ordinary _ _ B))
   (CsrPathSnapAllow.clean _ _ _ _ _ P G)).
 pose proof (proj1 (PipelineJump.address _ _ _ _ L E N T A J)) as H.
 fold x i old in H.
 assert (U: GprCommit.destination old i<>0) by (rewrite H;exact NZ).
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 destruct (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as (a&m&h&u&R&_).
 assert (K:(0<j)%nat) by (pose proof (MatchRobPath.bounds _ _ _ _ _ _ R);lia).
 assert (W:forall q,DutTrace.legal init env s q -> (0<q)%nat ->
 GprCommit.destination (fst(s q)) i=GprOrigin.destination (GprOrigin.source s q i)
 (RobFlags.exceptions (fst(s q)) i) (CsrIrq.taken (fst(s q)))).
 { intros [|q] D X;[lia|]. exact (GprOrigin.exact_destination _ _ _ _ _ D I). }
 rewrite <- (W _ P K). exact U.
Qed.
End Jump.
End PipelineDestination.

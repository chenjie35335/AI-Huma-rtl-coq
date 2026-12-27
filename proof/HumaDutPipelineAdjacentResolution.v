From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
Module PipelineAdjacentResolution.
Import MatchFtqRead PipelineAdjacentPredict.
Lemma same s u j n:(forall t,(t<=j)%nat -> u t=s t) ->
 NpcNextOrigin.origin u j n=NpcNextOrigin.origin s j n.
Proof.
 induction j;[reflexivity|]. intro D. cbn [NpcNextOrigin.origin].
 rewrite (D j ltac:(lia)),IHj by (intros;apply D;lia). reflexivity.
Qed.
Definition straight st i :=
 if ftq st i =? ftq st (S i) then lane st (S i)=lane st i+1
 else cur st (S i)=(cur st i+4) mod 2^32.
Definition actual st (l:bool):=word st (if l then 56567 else 56543).
Definition branch st i ex l :=
 if taken ex l then
  cur st (S i)=(if miss ex l then actual ex l else destination ex l)
 else straight st i.
Definition link (s:nat->IFF) j i :=
 let st:=fst(s j) in rst st=true -> active st (S i)=true ->
 if Npc.ctl st i then forall k l,NpcDeepRecord.source s j st i (S k) l ->
    branch st i (fst(s(S k))) l
 else straight st i.
Section Cycle.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Lemma plain : cur st (S i)=(cur st i+4) mod 2^32 <-> straight st i.
Proof.
 destruct (PipelineAdjacent.prior _ _ _ _ L i I A) as [X Y].
 destruct (PipelineAdjacent.issued _ _ _ _ L N i ltac:(lia) R X) as [k K].
 destruct (PipelineAdjacent.lane_pc _ _ _ _ L N i ltac:(lia) R X) as [P Q].
 pose proof (proj1 (PipelineAdjacent.lane_pc _ _ _ _ L N (S i) ltac:(lia) R Y)) as U.
 pose proof (ContAdjacent.linear _ _ _ _ _ L I) as D.
 unfold ContAdjacent.sequential in D. cbv zeta in D. rewrite K,Q,<-P,<-U in D.
 unfold straight,st. destruct (ftq (fst(s j)) i =? ftq (fst(s j)) (S i)) eqn:Z;
   match goal with Z:_ = ?v,D:_ <-> (if ?b then _ else _) |- _ => change (b=v) in Z;rewrite Z in D end;tauto.
Qed.
Lemma resolved : Npc.ctl st i=true ->
 exists k l, (S k<j)%nat /\ NpcDeepRecord.source s j st i (S k) l /\
 let ex:=fst(s(S k)) in
 Npc.target st i=(if taken ex l then (if miss ex l then actual ex l else destination ex l)
                  else (cur st i+4) mod 2^32) /\
 (miss ex l=false -> predicted ex l=taken ex l).
Proof.
 intro C. destruct (PipelineAdjacent.prior _ _ _ _ L i I A) as [X Y].
 assert (T:CsrIrq.taken st=false).
 { destruct (Frame.at_edge _ _ _ _ L) as [d H].
   unfold EdgeRetire.rob_valid in Y. apply Z.eqb_eq in Y.
   rewrite Reclaim.extract, (RobGrant.single_mask d (fst(s j)) H) in Y by lia.
   unfold st. destruct (CsrIrq.taken (fst(s j)));[|reflexivity]. clear - I Y. revert I Y. generalize i. intros a I0 Y0. do 7 (destruct a;[discriminate|]). lia. }
 destruct (PipelineExtend.extend _ _ _ _ i L N ltac:(lia) R X) as (e&u&K&M&E&B&D).
 pose proof (PipelineAdjacentControl.source_at _ _ _ _ K M) as H.
 cbv zeta in H. rewrite B in H. specialize (H E).
 rewrite (proj1 (D j (le_n j))) in H. destruct (H C T) as (k&l&J&O&P&F&Z).
 unfold NpcDeepRecord.source in O.
 rewrite (same s u j _ ltac:(intros;apply D;lia)) in O.
 rewrite (proj1 (D (S k) ltac:(lia))) in P,F,Z.
 destruct (PipelineAdjacent.issued _ _ _ _ L N i ltac:(lia) R X) as [a G].
 rewrite (PclenShared.fixed _ _ _ _ i a L ltac:(lia) G) in F.
 clear H. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))) as [d H].
 exists k,l. refine (conj J (conj O _)). cbv zeta.
 destruct (PipelineAdjacentPredict.both _ _ H l) as [Diag Miss].
 unfold sequential in Diag. rewrite P,F in Diag. unfold st,actual.
 rewrite Z,Diag,Miss. destruct (taken _ _).
 - destruct (predicted _ _);cbn [andb];[|split;[reflexivity|discriminate]].
   destruct (destination _ _ =? _) eqn:Eq;[apply Z.eqb_eq in Eq;rewrite Eq|];split;reflexivity.
 - split;[reflexivity|trivial].
Qed.
Lemma transfer : Npc.ctl st i=true ->
 (cur st (S i)=Npc.target st i <->
 forall k l,NpcDeepRecord.source s j st i (S k) l -> branch st i (fst(s(S k))) l).
Proof.
 intro C. destruct (resolved C) as (k&l&J&O&Q&_).
 assert (X:cur st (S i)=Npc.target st i <-> branch st i (fst(s(S k))) l).
 { unfold branch. rewrite Q. destruct (taken _ _);[reflexivity|exact plain]. }
 split.
 - intros D t b U. unfold NpcDeepRecord.source in U,O. rewrite O in U.
   injection U as <- <-. exact (proj1 X D).
 - intro H. exact (proj2 X (H k l O)).
Qed.
End Cycle.
Theorem reduce init env s j i:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 (i<7)%nat -> (PipelineAdjacent.link s j i <-> link s j i).
Proof.
 intros L N I. unfold PipelineAdjacent.link,link,straight. cbv zeta.
 split;intros H R A;specialize (H R A);destruct (Npc.ctl _ _) eqn:C;try exact H.
 - exact (proj1 (transfer _ _ _ _ L N i I R A C) H).
 - exact (proj2 (transfer _ _ _ _ L N i I R A C) H).
Qed.
(* A failure inside a line on consecutive lanes has to be a real taken
   branch. The surviving BRU source distinguishes a predicted redirect
   from a recovery, even if a misprediction did not change the PC. *)
Theorem interior init env s j i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 (i<7)%nat -> let st:=fst(s j) in
 ftq st i=ftq st (S i) -> lane st (S i)=lane st i+1 ->
 (~PipelineAdjacent.link s j i <->
 rst st=true /\ active st (S i)=true /\ Npc.ctl st i=true /\
 exists k l,(S k<j)%nat /\ NpcDeepRecord.source s j st i (S k) l /\
 let ex:=fst(s(S k)) in taken ex l=true /\
 ((miss ex l=false /\ predicted ex l=true /\ destination ex l<>(cur st i+4) mod 2^32) \/
  (miss ex l=true /\ actual ex l<>(cur st i+4) mod 2^32))).
Proof.
 intros L N I st F G.
 rewrite (reduce _ _ _ _ _ L N I). unfold link. cbv zeta. fold st.
 assert (P:straight st i) by (unfold straight;rewrite F,Z.eqb_refl;exact G).
 split.
 - intro H. destruct (rst st) eqn:R;[|exfalso;apply H;discriminate].
   destruct (active st (S i)) eqn:A;[|exfalso;apply H;intros _;discriminate].
   destruct (Npc.ctl st i) eqn:C;[|exfalso;apply H;intros _ _;exact P].
   refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
   destruct (resolved _ _ _ _ L N i I R A C) as (k&l&J&O&_&B).
   assert (D:~branch st i (fst(s(S k))) l).
   { intro D. apply H. intros _ _ t b U. unfold NpcDeepRecord.source in U,O.
     unfold st in U. rewrite O in U. injection U as <- <-. exact D. }
   exists k,l. refine (conj J (conj O _)). cbv zeta. unfold branch in D.
   destruct (taken _ _) eqn:V;[|contradiction]. split;[reflexivity|].
   pose proof (proj2 (plain _ _ _ _ L N i I R A) P) as Q. fold st in Q. rewrite Q in D.
   destruct (miss _ _) eqn:M;[right;split;congruence|left;specialize (B eq_refl);repeat split;congruence].
 - intros (R&A&C&k&l&J&O&V&B) D. specialize (D R A). rewrite C in D.
   specialize (D k l O). unfold branch in D. rewrite V in D.
   pose proof (proj2 (plain _ _ _ _ L N i I R A) P) as Q. fold st in Q.
   destruct B as [(M&_&X)|[M X]];rewrite M in D;congruence.
Qed.
End PipelineAdjacentResolution.

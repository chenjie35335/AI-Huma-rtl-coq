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
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineAdjacentBlock HumaDutPipelineAdjacentSeam HumaDutNpcDeepPorts.
From Huma Require Import HumaDutPipelineAdjacentBase HumaDutPipelineAdjacentHit.
From Huma Require Import HumaDutPipelineAdjacentAcross HumaDutPipelineAdjacentOrigin
 HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbOrigin.
From Huma Require Import HumaDutPipelineAdjacentForecast HumaDutPipelineAdjacentEnd
 HumaDutPipelineAdjacentPlain HumaDutPipelineAdjacentCorrection HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineAdjacentFlow HumaDutPipelineFrontSeq.
Module PipelineAdjacentFetch.
Import MatchFtqRead PipelineAdjacentBase PipelineAdjacentFlow.
(* Only a sequential fetch straddling the end of the cache line loses low bits. *)
Definition tail_offset st i:=
 if dir st i then 0 else if cur st i mod 64 <=? 60 then 0 else cur st i mod 4.
Definition address (s:nat->IFF) j i:=let st:=fst(s j) in
 match redirect s j i with
 | Some x => word (fst(s x)) 158389
 | None => NpcDeepJalRead.target st (ftq st i) + tail_offset st i
 end.
Definition check (s:nat->IFF) j i:=let st:=fst(s j) in
 rst st=true -> active st (S i)=true -> ftq st i<>ftq st (S i) ->
 base st i=address s j i.
Lemma clipped z:60<z mod 64 ->
 ((z+4) mod 2^32 /64)*64 + z mod 4=(z+4) mod 2^32.
Proof.
 intro B. pose proof (Z.mod_pos_bound z 64 ltac:(lia)).
 pose proof (Z.div_mod z 64 ltac:(lia)).
 pose proof (Z.div_mod z 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound z 4 ltac:(lia)).
 change (2^32) with 4294967296.
 pose proof (Z.div_mod (z+4) 4294967296 ltac:(lia)).
 pose proof (Z.div_mod ((z+4) mod 4294967296) 64 ltac:(lia)).
 pose proof (Z.mod_pos_bound ((z+4) mod 4294967296) 64 ltac:(lia)). lia.
Qed.
Section Fetch.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Lemma sequential (R:rst st=true) (A:active st (S i)=true) (F:ftq st i<>ftq st (S i)) (U:redirect s j i=None) (D:dir st i=false):
 NpcDeepJalRead.target st (ftq st i)+tail_offset st i=(cur st i+4) mod 2^32.
Proof.
 destruct (PipelineAdjacentForecast.packet _ _ _ _ L N i I R A) as (h&k&t&p&x&P&X&B&V&Y&T).
 assert (K:(x<7)%nat -> NpcDeepJalIbRank.on (fst(s h)) (S x)=false).
 { pose proof (terminal _ _ _ _ L N i I R A h F U (proj1 (proj2 (proj2 (proj2 P))))) as Q.
   rewrite X,Nat2Z.id in Q. exact Q. }
 unfold dir in D.
 pose proof (PipelineFrontSeq.last _ _ _ _ i _ _ _ _ _ L ltac:(lia) P X B V K (eq_trans (eq_sym Y) D)) as H.
 change (word (fst(s k)) 277363=(if cur st i mod 64 <=? 60 then (cur st i+4) mod 2^32
   else ((cur st i+4) mod 2^32 /64)*64)) in H.
 fold st in T. unfold tail_offset,dir. rewrite D,T,H.
 destruct (cur st i mod 64 <=? 60) eqn:E;[apply Z.add_0_r|].
 exact (clipped _ (proj1 (Z.leb_gt _ _) E)).
Qed.
Lemma predicted (R:rst st=true) (A:active st (S i)=true) (F:ftq st i<>ftq st (S i)):
 (if Npc.ctl st i then Npc.target st i else (cur st i+4) mod 2^32)=address s j i.
Proof.
 pose proof (PipelineAdjacentFlow.target _ _ _ _ L N i I R A) as Z. fold st in Z. rewrite Z.
 unfold expected,address. cbv zeta. fold st. destruct (redirect s j i) eqn:U;[reflexivity|].
 destruct (dir st i) eqn:D.
 - unfold tail_offset. now rewrite D,Z.add_0_r.
 - symmetry. exact (sequential R A F U D).
Qed.
Theorem reduce:PipelineAdjacent.link s j i <-> check s j i.
Proof.
 destruct (Z.eq_dec (ftq st i) (ftq st (S i))) as [F|F].
 - split;[intros _ _ _ X;contradiction|intro].
   exact (proj1 (PipelineAdjacent.ports _ _ _ _ L N i I)
    (PipelineAdjacentAcross.packet _ _ _ _ L N i I F)).
 - assert (E:(ftq st i=?ftq st (S i))=false) by (apply Z.eqb_neq;exact F).
   unfold PipelineAdjacent.link,check. cbv zeta. fold st.
   split.
   + intros H R A _. specialize (H R A).
     pose proof (first _ _ _ _ L N i I R A F) as Q. fold st in Q. rewrite <- (predicted R A F),<- Q.
     rewrite E in H. destruct (Npc.ctl st i);exact H.
   + intros H R A. specialize (H R A F).
     pose proof (first _ _ _ _ L N i I R A F) as Q. fold st in Q. rewrite <- (predicted R A F),<- Q in H.
     rewrite E. destruct (Npc.ctl st i);exact H.
Qed.
End Fetch.
End PipelineAdjacentFetch.

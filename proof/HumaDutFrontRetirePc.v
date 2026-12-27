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
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBareLive HumaDutWalkNextBareReply HumaDutWalkNextBareGroup
  HumaDutWalkNextBareTrace HumaDutWalkNextMode HumaDutWalkNextPa HumaDutWalkNext
  HumaDutWalkPorts HumaDutRetirement HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutMatchDiag HumaDutMatchDiagField HumaDutMatchDiagVa
  HumaDutMatchDiagLive HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchFtqOrigin
  HumaDutMatchFtqRead HumaDutMatchFtqLogic.
Import MatchDiagField MatchDiagTrace MatchDiagJoint MatchFtqRead.
From Huma Require Import HumaDutWalkNextIqStep HumaDutWalkNextIqArray HumaDutWalkNextIqRead
  HumaDutWalkNextBareFtq HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutWalkNextIqOrigin HumaDutWalkNextIqLine HumaDutMatchDiagAll.
Import WalkIqOrigin.
From Huma Require Import HumaDutFrontPacket HumaDutRankAligned HumaDutNpcDeepPorts HumaDutNpcDeepJalRead
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalFifoLane.
Module FrontRetirePc.
Theorem address init env s j i h k t p : DutTrace.legal init env s j -> (i<8)%nat ->
 FrontPacket.path env s j (ftq (cycle s j) i) h k t p ->
 pc_for (WalkGroup.source (cycle s t)) (lane (cycle s j) i)=
 Capture.prior (cycle s j) i HumaDutSlotsBank0.pc pc_in.
Proof.
 intros L I X. pose proof (RankAligned.pc _ _ _ _ _ _ _ _ _ L X) as P.
 destruct X as (T&K&_&W&A&_).
 destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 set (old:=cycle s j) in *.
 destruct (MatchFtqRead.read d old i H U I) as (Q&B&_).
 rewrite (NpcDeepPorts.retiring d old i H U I).
 change (pc_for (WalkGroup.source (cycle s t)) (lane old i)=
    NpcDeepJalRead.pc_at old (ftq old i) (lane old i)).
 pose proof (proj2 (proj2 (NpcDeepJalWriteHistory.latest _ _ _ _ _ _ _ L Q B W))) as R.
 fold (MatchFront.cycle s h) in R. rewrite (NpcDeepJalFifoLane.origin _ _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ h L ltac:(lia)) B A) in R.
 change (NpcDeepJalRead.pc_at old (ftq old i) (lane old i)=
    NpcDeepJalFifoLane.pc (cycle s k) (lane old i) mod 2^32) in R.
 rewrite R.
 destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia))) as [e G].
 unfold pc_for,NpcDeepJalFifoLane.pc. rewrite Z.mod_mod by lia.
 change ((cut (WalkGroup.source (cycle s t)) 415 32 + lane old i*4) mod 2^32=
    (NpcDeepJalFifoBase.fetch (cycle s k)+4*lane old i) mod 2^32).
 change (word (cycle s t) 160128=NpcDeepJalFifoBase.fetch (cycle s k)) in P.
 rewrite (proj1 (WalkGroup.fields e (cycle s t) G)),P,Z.mul_comm. reflexivity.
Qed.
Definition active env s j t :=
 let i:=Slots.slot (env (S j)) in
 MatchDiagLive.lane_bit (view (WalkGroup.source (cycle s t)) Valid) (lane (cycle s j) i)=1.
End FrontRetirePc.

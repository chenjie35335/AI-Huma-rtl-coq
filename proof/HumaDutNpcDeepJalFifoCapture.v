From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge HumaDutNpcDeepJalFifoMux
 HumaDutMatchDecodeBus HumaDutWbRobRetained HumaDutNpcDeepJalWriteControl HumaDutNpcNextDirect HumaDutMatchFtqOrigin.

Module NpcDeepJalFifoCapture.
Import NpcDeepJalWritePc.
Definition sources:=[Tap 173519 32 None 336 1;Tap 173529 32 None 325 862;
 Tap 173540 32 None 325 863;Tap 173550 32 None 325 864;
 Tap 173561 32 None 325 865;Tap 173571 32 None 325 866;
 Tap 173582 32 None 325 867;Tap 173592 32 None 325 868].
Definition src l:=nth (Z.to_nat l) sources (Tap 0 32 None 0 0).
Definition v a:=Wire 32 (src a).
Definition packed:=Cat (Cat (Cat (v 0) (v 1)) (Cat (v 2) (v 3))) (Cat (Cat (v 4) (v 5)) (Cat (v 6) (v 7))).
Definition offset l:=(7-l)*32.
Definition held l:=Tap (260480+l) 32 None 865 (1421+Z.to_nat l).
Definition update l:=Tap 276431 256 (Some (offset l)) 340 1.
Lemma cert : valid packed.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma coords st l : 0<=l<8 ->
 field packed (offset l) 32=Some (Some (src l)) /\ Capture.ff 32 (held l) (update l) /\
 input_pc st l=pick st 32 (src l).
Proof.
 intro L. assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E. remember (Z.to_nat l) as n.
 do 8 (destruct n;[split;[reflexivity|split;[vm_compute;repeat constructor;discriminate|reflexivity]]|]);lia.
Qed.
Theorem edge init env s j l :
 DutTrace.legal init env s (S j) -> flag (env j) 2=true -> 0<=l<8 ->
 word (fst(s(S j))) (260480+l)=input_pc (fst(s j)) l.
Proof.
 intros L R B. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H Y]].
 unfold MatchDecodeBus.powered in Y. rewrite R in Y.
 destruct (coords (fst(s j)) l B) as (F&G&K).
 pose proof (Capture.capture _ _ _ P V _ _ _ G) as E.
 change (word (fst(s(S j))) (260480+l)=StqWrite.cut (word (fst(s j)) 276431) (offset l) 32) in E.
 assert (M:word (fst(s j)) 276431=val (fst(s j)) packed).
 { exact (same d _ _ _ _ (LoadLogic.mux d _ H 276431 340 1 256 2 (expr packed) (RV.lit 256 0)
     true _ 0 ltac:(vm_compute;reflexivity) ltac:(lia) Y
     (ArbBus.evaluate d _ packed H cert) ltac:(split;[lia|reflexivity]))). }
 rewrite E,M,K.
 exact (ArbBus.slice d _ packed (offset l) 32 _ H cert ltac:(unfold offset;lia) ltac:(lia)
   ltac:(change (offset l+32<=256);unfold offset;lia) F).
Qed.
End NpcDeepJalFifoCapture.

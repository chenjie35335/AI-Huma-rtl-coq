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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutPclenFifoRead HumaDutMatchHold HumaDutMatchFront HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutStq
 HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge.
Import MatchFront.
From Huma Require Import HumaDutNpcDeepJalIqInstr.
From Huma Require Import HumaDutFrontStage.
Module NpcDeepJalIqCode.
Import NpcDeepJalIqInstr.
Definition pin l:=Tap (stage l) 32 None 129 (Z.to_nat (828+4*l)).
Definition line l:=Wire 32 (pin l).
Definition group:=Cat (Cat (Cat (line 0) (line 1)) (Cat (line 2) (line 3)))
   (Cat (Cat (line 4) (line 5)) (Cat (line 6) (line 7))).
Definition nop:=512238986795127089098788752282005502258924583649750636052210985730067.
Definition pos l:=(7-l)*32.
Definition src l:=Tap 276433 256 (Some (pos l)) 131 139.
Lemma valid:ArbBus.valid group.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma mapped l:0<=l<8 -> Capture.ff 32 (held l) (src l) /\
 ArbBus.field group (pos l) 32=Some (Some (pin l)).
Proof.
 intros B. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Theorem edge init env s j l:
 DutTrace.legal init env s (S j) -> 0<=l<8 -> flag (env j) 2=true ->
 word (cycle s (S j)) (260469+l)=word (cycle s j) (stage l).
Proof.
 intros L B R. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H Y]].
 unfold MatchDecodeBus.powered in Y. rewrite R in Y.
 destruct (mapped _ B) as [F M].
 pose proof (Capture.capture _ _ _ P V _ _ _ F) as C.
 change (word (cycle s (S j)) (260469+l)=StqWrite.cut (word (cycle s j) 276433) (pos l) 32) in C.
 pose proof (MatchFtqBus.same d (cycle s j) _ _ _ (LoadLogic.mux d (cycle s j) H 276433 131 139 256 2
  (expr group) (RV.lit 256 nop) true (val (cycle s j) group) nop ltac:(vm_compute;reflexivity) ltac:(lia) Y
  (ArbBus.evaluate d (cycle s j) _ H valid) ltac:(split;[unfold nop;lia|reflexivity]))) as G.
 rewrite C,G. exact (ArbBus.slice d (cycle s j) group (pos l) 32 _ H valid ltac:(unfold pos;lia)
  ltac:(lia) ltac:(change (pos l+32<=256);unfold pos;lia) M).
Qed.
Theorem origin init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> allocation env s j=Sent u ->
 word (cycle s j) (stage l)=instruction (cycle s u) l.
Proof.
 intros L B A.
 apply (FrontStage.project _ _ _ _ _ (fun a=>word (cycle s a) (stage l)) _ L A).
 - intros b P R T. exact (accepted _ _ _ _ _ _ P B T R).
 - intros a P [Y R]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (selected d (cycle s (S a)) l H B),R. exact (edge _ _ _ _ _ P B Y).
Qed.
End NpcDeepJalIqCode.

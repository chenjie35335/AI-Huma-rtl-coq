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

From Huma Require Import HumaDutNpcDeepJalFifoCapture HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBase.
From Huma Require Import HumaDutFrontStage.
Module NpcDeepJalFifoLane.
Import MatchFront NpcDeepJalWritePc NpcDeepJalFifoBase NpcDeepJalFifoCapture.
Definition addr l:=nth (Z.to_nat l) [173464;173361;173377;173393;173410;173427;173443;173461] 0.
Definition pc st l:=(fetch st+4*l) mod 2^32.
Lemma wired l : 0<=l<8 ->
 located 865 (1421+Z.to_nat l) (260480+l) 32 /\
 located (if l=?0 then 330%nat else 323%nat) (if l=?0 then 425%nat else (593+Z.to_nat l)%nat) (addr l) 32 /\
 row_at cells (Bus.page (src l)) (Bus.index (src l))=Some (assignment (Bus.key (src l)) 32
  (VExprCond (node 158741) (node (addr l)) (node (260480+l)))).
Proof.
 intro L. assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E. remember (Z.to_nat l) as n.
 do 8 (destruct n;[vm_compute;repeat split;reflexivity|]);lia.
Qed.
Lemma plus l : 0<l<8 ->
 row_at cells 323 (593+Z.to_nat l)=Some (assignment (addr l) 32
  (VExprBinOp VBinAdd (node 173327) (RV.lit 32 (4*l)))).
Proof.
 intro L. assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E. remember (Z.to_nat l) as n.
 destruct n;[lia|]. do 7 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
Lemma add d st l : observed d st -> 0<l<8 -> word st (addr l)=(word st 173327+4*l) mod 2^32.
Proof.
 intros H B. destruct (PhysicalPc.get d st H 173327 32 318 769 ltac:(vm_compute;auto)) as [X A].
 apply (same d st _ 32). split;[apply Z.mod_pos_bound;lia|].
 apply (compute _ _ H _ _ _ _ _ _ (plus _ B)).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in A. rewrite A.
 change (value 32 (Z.land (((word st 173327 mod 2^32+4*l mod 2^32) mod 2^32) mod 2^32) (Z.ones 32))
          = value 32 ((word st 173327+4*l) mod 2^32)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small (4*l) (2^32)) by lia. reflexivity.
Qed.
Lemma choose d st l : observed d st -> 0<=l<8 ->
 input_pc st l=if MatchHold.ready st then word st (addr l) else word st (260480+l).
Proof.
 intros H B. destruct (wired _ B) as (P&Q&R).
 assert (E:input_pc st l=word st (Bus.key (src l))).
 { rewrite (proj2 (proj2 (coords st l B))). unfold pick,src.
   assert (U:l=Z.of_nat (Z.to_nat l)) by lia. rewrite U. remember (Z.to_nat l) as i.
   do 8 (destruct i;[reflexivity|]);lia. }
 rewrite E. exact (same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ R ltac:(lia)
  (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto))
  (PhysicalPc.get _ _ H _ _ _ _ Q) (PhysicalPc.get _ _ H _ _ _ _ P))).
Qed.
Lemma transferred init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> transfer s j=Sent u ->
 word (cycle s j) (addr l)=pc (cycle s u) l.
Proof.
 intros L B T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold pc. destruct (Z.eq_dec l 0) as [->|N].
 - change (word (cycle s j) 173464=(fetch (cycle s u)+0) mod 2^32).
   rewrite Z.add_0_r, <- (first_pc _ _ _ _ _ L T).
   symmetry. apply Z.mod_small. exact (proj1 (PhysicalPc.get d _ H 173464 32 330 425 ltac:(vm_compute;auto))).
 - rewrite (add d (cycle s j) l H ltac:(lia)),(proj1 (base _ _ _ _ _ L T)). reflexivity.
Qed.
Theorem origin init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> allocation env s j=Sent u ->
 input_pc (cycle s j) l=pc (cycle s u) l.
Proof.
 intros L B A.
 apply (FrontStage.project _ _ _ _ _ (fun a=>input_pc (cycle s a) l) _ L A).
 - intros b P R T. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (choose d (cycle s b) _ H B),R. exact (transferred _ _ _ _ _ _ P B T).
 - intros a P [Y R]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (choose d (cycle s (S a)) _ H B),R. exact (edge _ _ _ _ _ P Y B).
Qed.
End NpcDeepJalFifoLane.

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

From Huma Require Import HumaDutFrontStage.
Module NpcDeepJalFifoTrace.
Import MatchFront NpcDeepJalFifoBits NpcDeepJalWriteBus NpcDeepJalFifoMux.
Lemma sent init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> transfer s j=Sent u ->
 selected (cycle s j) l=word (cycle s u) (277467-3*l) /\ target (cycle s j)=word (cycle s u) 277363.
Proof.
 intros L B T. unfold transfer in T. unfold selected,target.
 destruct (flag (cycle s j) 158769);[inversion T;auto|].
 destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (PclenFifoRead.read d (cycle s j) H U) as [Q R]. rewrite R.
 split.
 - exact (NpcDeepJalFifoEdge.sent init env s j (head (cycle s j)) u (281+l) 1 _ L Q ltac:(lia) ltac:(lia) ltac:(lia) (directions _ B) T).
 - exact (NpcDeepJalFifoEdge.sent init env s j (head (cycle s j)) u 1119 32 _ L Q ltac:(lia) ltac:(lia) ltac:(lia) targets T).
Qed.
Lemma edge init env s j :
 DutTrace.legal init env s (S j) -> flag (env j) 2=true ->
 let st:=cycle s j in let after:=cycle s (S j) in
 word after 260496=payload st /\ word after 260478=word st 173600.
Proof.
 intros L R st after. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H Y]].
 unfold MatchDecodeBus.powered in Y. rewrite R in Y. split.
 - pose proof (EdgeRetire.capture p st after 260496 8 276430 865 1437 332 10 P V
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
   replace (word after 260496) with (word st 276430) by (unfold word;now rewrite C).
   exact (same d st _ _ _ (LoadLogic.mux d st H 276430 332 10 8 2 packet (RV.lit 8 0)
     true (payload st) 0 ltac:(vm_compute;reflexivity) ltac:(lia) Y
     (bits d st H) ltac:(split;[lia|reflexivity]))).
 - pose proof (EdgeRetire.capture p st after 260478 32 276424 865 1419 365 327 P V
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
   replace (word after 260478) with (word st 276424) by (unfold word;now rewrite C).
   exact (same d st _ _ _ (LoadLogic.mux d st H 276424 365 327 32 2 (node 173600) (RV.lit 32 0)
     true (word st 173600) 0 ltac:(vm_compute;reflexivity) ltac:(lia) Y
     (PhysicalPc.get d st H 173600 32 361 16 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity]))).
Qed.
Theorem origin init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> allocation env s j=Sent u ->
 Z.testbit (payload (cycle s j)) l=Z.testbit (word (cycle s u) (277467-3*l)) 0 /\
 word (cycle s j) 173600=word (cycle s u) 277363.
Proof.
 intros L B A.
 assert (X:(Z.testbit (payload (cycle s j)) l,word (cycle s j) 173600)=
           (Z.testbit (word (cycle s u) (277467-3*l)) 0,word (cycle s u) 277363)).
 { apply (FrontStage.project _ _ _ _ _
    (fun a=>(Z.testbit (payload (cycle s a)) l,word (cycle s a) 173600)) _ L A).
   - intros b P R T. destruct (Frame.at_edge _ _ _ _ P) as [d H].
     destruct (sent _ _ _ _ _ _ P B T) as [D E].
     rewrite (direction d (cycle s b) _ H B),(address d (cycle s b) H),R,D,E. reflexivity.
   - intros a P [Y R]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
     destruct (edge _ _ _ _ P Y) as [D E].
     rewrite (direction d (cycle s (S a)) _ H B),(address d (cycle s (S a)) H),R,D,E. reflexivity. }
 exact (conj (f_equal (@fst bool Z) X) (f_equal (@snd bool Z) X)).
Qed.
End NpcDeepJalFifoTrace.

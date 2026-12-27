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
From Huma Require Import HumaDutNpcDeepJalIqForward HumaDutNpcDeepJalFifoMux.
Module PipelineIqFault.
Import NpcDeepJalFifoMux.
Definition stage l:=NpcDeepJalIqInstr.stage l+1.
Definition held l:=Tap 260479 8 (Some l) 865 1420.
Definition delivered i:=nth (Z.to_nat i) [173332;173348;173365;173381;173397;173414;173431;173448] 0.
Definition src_bit i:=Tap 160399 617 (Some (256+i)) 105 690.
Lemma wires i:0<=i<8 -> proper 1 (src_bit i) /\ proper 1 (fifo (265+i)) /\
 row_at cells 124 (Z.to_nat (296+4*i))=Some (assignment (delivered i) 1
 (VExprCond (node 158769) (tap_expr 1 (src_bit i)) (tap_expr 1 (fifo (265+i))))) /\
 proper 1 (held i) /\ located 124 (Z.to_nat (296+4*i)) (delivered i) 1 /\
 row_at cells 129 (Z.to_nat (830+4*i))=Some (assignment (stage i) 1
 (VExprCond (node 158741) (node (delivered i)) (tap_expr 1 (held i)))).
Proof.
 intros Q. replace i with (Z.of_nat (Z.to_nat i)) by lia. remember (Z.to_nat i) as n.
 do 8 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma accepted init env s j u i :
 DutTrace.legal init env s j -> 0<=i<8 -> transfer s j=Sent u ->
 word (cycle s j) (delivered i)=StqWrite.cut (word (cycle s u) 160399) (256+i) 1.
Proof.
 intros L B T. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (wires i B) as (A&P&C&_).
 pose proof (MatchFtqBus.same d (cycle s j) _ _ _ (LoadLogic.mux d (cycle s j) H _ _ _ _ _ _ _ _ _ _ C ltac:(lia)
  (tap_bit d (cycle s j) H 158769 122 240 ltac:(vm_compute;auto))
  (good_tap d (cycle s j) H 1 _ ltac:(lia) A) (good_tap d (cycle s j) H 1 _ ltac:(lia) P))) as E.
 rewrite E. unfold transfer in T. destruct (flag (cycle s j) 158769);[inversion T;reflexivity|].
 destruct (PclenFifoRead.read d (cycle s j) H U) as [Q R].
 change (StqWrite.cut (word (cycle s j) 173307) (265+i) 1=StqWrite.cut (word (cycle s u) 160399) (256+i) 1).
 rewrite R. pose proof (NpcDeepJalFifoEdge.sent init env s j (PclenFifoRead.head (cycle s j)) u 265 16 _
    L Q ltac:(lia) ltac:(lia) ltac:(lia) NpcDeepJalIqForward.layout T) as M.
 change (StqWrite.cut (PclenFifoRead.entry (cycle s j) (PclenFifoRead.head (cycle s j))) 265 16=StqWrite.cut (word (cycle s u) 160399) 256 16) in M.
 pose proof (f_equal (fun z=>MatchExtract.cut z i 1) M) as G.
 exact (eq_trans (eq_sym (MatchExtract.nested (PclenFifoRead.entry (cycle s j) (PclenFifoRead.head (cycle s j))) 265 16 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))
   (eq_trans G (MatchExtract.nested (word (cycle s u) 160399) 256 16 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))).
Qed.
Lemma selected d st l:observed d st -> 0<=l<8 ->
 word st (stage l)=if MatchHold.ready st then word st (delivered l)
 else StqWrite.cut (word st 260479) l 1.
Proof.
 intros H B. destruct (wires _ B) as (_&_&_&P&C&T).
 exact (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ T ltac:(lia)
    (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H _ _ _ _ C) (good_tap d st H 1 _ ltac:(lia) P))).
Qed.
Definition pin l:=Tap (stage l) 1 None 129 (Z.to_nat (830+4*l)).
Definition line l:=Wire 1 (pin l).
Definition group:=Cat (Cat (Cat (line 7) (line 6)) (Cat (line 5) (line 4)))
   (Cat (Cat (line 3) (line 2)) (Cat (line 1) (line 0))).
Lemma valid:ArbBus.valid group.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma mapped l:0<=l<8 -> ArbBus.field group l 1=Some (Some (pin l)).
Proof.
 intros B. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Theorem edge init env s j l:
 DutTrace.legal init env s (S j) -> 0<=l<8 -> flag (env j) 2=true ->
 StqWrite.cut (word (cycle s (S j)) 260479) l 1=word (cycle s j) (stage l).
Proof.
 intros L B R. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H Y]].
 unfold MatchDecodeBus.powered in Y. rewrite R in Y.
 pose proof (EdgeRetire.capture p (cycle s j) (cycle s (S j)) 260479 8 276432 865 1420 131 142 P V
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
 pose proof (MatchFtqBus.same d (cycle s j) _ _ _ (LoadLogic.mux d (cycle s j) H 276432 131 142 8 2
  (expr group) (RV.lit 8 0) true (val (cycle s j) group) 0 ltac:(vm_compute;reflexivity) ltac:(lia) Y
  (ArbBus.evaluate d (cycle s j) _ H valid) ltac:(split;[lia|reflexivity]))) as G.
 replace (word (cycle s (S j)) 260479) with (word (cycle s j) 276432) by (unfold word;now rewrite C).
 rewrite G. exact (ArbBus.slice d (cycle s j) group l 1 _ H valid ltac:(lia)
  ltac:(lia) ltac:(change (l+1<=8);lia) (mapped _ B)).
Qed.
Theorem origin init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> allocation env s j=Sent u ->
 word (cycle s j) (stage l)=StqWrite.cut (word (cycle s u) 160399) (256+l) 1.
Proof.
 intros L B A.
 apply (FrontStage.project _ _ _ _ _ (fun a=>word (cycle s a) (stage l)) _ L A).
 - intros b P R T. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (selected d (cycle s b) l H B),R. exact (accepted _ _ _ _ _ _ P B T).
 - intros a P [Y R]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (selected d (cycle s (S a)) l H B),R. exact (edge _ _ _ _ _ P B Y).
Qed.
End PipelineIqFault.

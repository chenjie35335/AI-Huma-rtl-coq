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
From Huma Require Import HumaDutWbRobMask HumaDutPclenFifoData HumaDutPtabCount HumaDutPtabFlow HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutPtabPipeline HumaDutPtabIssue HumaDutPtabCredit HumaDutMatchPipeEdge
 HumaDutMatchTree HumaDutMatchExtract HumaDutMatchDecodeBus HumaDutReadRoute HumaDutCsrIrq HumaDutWbRobRetained.
Import MatchFront.
From Huma Require Import HumaDutNpcDeepJalFaRead HumaDutNpcDeepJalFaEdge HumaDutNpcDeepJalFaFan HumaDutNpcDeepJalFaMask.
Module NpcDeepJalFaOrigin.
Import NpcDeepJalFaRead NpcDeepJalFaEdge.
Fixpoint stored (s:nat->IFF) j q :=
 match j with
 | O=>None
 | S m=>if writes (cycle s m) q then Some m else stored s m q
 end.
Definition source s j:=stored s j (head (cycle s j)).
Lemma saved init env s j q t i :
 DutTrace.legal init env s j -> 0<=q<16 -> 0<=i<32 -> stored s j q=Some t ->
 (t<j)%nat /\ Z.testbit (item (cycle s j) q) i=Z.testbit (word (cycle s t) 168277) i.
Proof.
 induction j as [|j IH];intros L Q I P;[discriminate|].
 unfold cycle. rewrite (edge _ _ _ _ _ _ L Q I).
 cbn [stored] in P. unfold group. unfold cycle in P.
 destruct (writes (fst (s j)) q).
 - inversion P. split;[lia|reflexivity].
 - destruct (IH (DutEdge.previous _ _ _ _ L) Q I P) as [A B]. split;[lia|exact B].
Qed.
Theorem read init env s j t : DutTrace.legal init env s j -> source s j=Some t ->
 word (cycle s j) 160228=word (cycle s t) 168277.
Proof.
 intros L O. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (NpcDeepJalFaRead.read d (cycle s j) H U) as [Q A].
 unfold result_word in A. pose proof (proj1 (saved _ _ _ _ _ _ 0 L Q ltac:(lia) O)) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [e E].
 pose proof (proj1 (PhysicalPc.get d (cycle s j) H 160228 32 105 686 ltac:(vm_compute;auto))) as R.
 pose proof (proj1 (PhysicalPc.get e (cycle s t) E 168277 32 57 328 ltac:(vm_compute;auto))) as S0.
 apply Z.bits_inj'. intros i I. destruct (Z_lt_ge_dec i 32).
 - rewrite A. exact (proj2 (saved _ _ _ _ _ _ i L Q ltac:(lia) O)).
 - rewrite <- (Z.mod_small _ _ R),<- (Z.mod_small _ _ S0),!Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma latest s j t :
 (t<j)%nat -> writes (cycle s t) (head (cycle s j))=true ->
 (forall m,(t<m<j)%nat -> writes (cycle s m) (head (cycle s j))=false) ->
 source s j=Some t.
Proof.
 unfold source. generalize (head (cycle s j)). intro q.
 induction j as [|j IH];intros L V A;[lia|]. cbn [stored].
 destruct (Nat.eq_dec t j) as [->|N];[rewrite V;reflexivity|].
 rewrite (A j ltac:(lia)). apply IH;[lia|exact V|intros;apply A;lia].
Qed.
End NpcDeepJalFaOrigin.

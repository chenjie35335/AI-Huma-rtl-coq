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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
From Huma Require Import HumaDutExDivZero.
From Huma Require Import HumaDutExDivShape.
From Huma Require Import HumaDutExDivSound HumaDutExDivRows HumaDutExDivTrace
 HumaDutExDivSign HumaDutExDivLoad HumaDutExDivTrans.
From Huma Require Import HumaDutExDivMode HumaDutExDivRoute HumaDutExDivBus
 HumaDutExDivRef HumaDutArbResults.
From Huma Require Import HumaDutExDivFinal HumaDutExDivRefArith HumaDutExDivRefSigned HumaDutStqWrite.
From Huma Require Import HumaDutExDivAgreement HumaDutNoWrite HumaDutResult HumaDutResultPath
 HumaDutRdPlan HumaDutRdDecode HumaDutRdLookup HumaDutLoadDecode.
From Huma Require Import HumaDutExDivCommit HumaDutArb HumaDutArbProducer HumaDutArbHistory
 HumaDutExMulRetire HumaDutUValue HumaDutFetchLine HumaDutGprData HumaDutCsrEvent.
Module ExDivGpr.
Import ExDiv ExDivSign ExDivTrans ExDivTrace ExDivRoute ExDivBus ExDivFinal.
Lemma write init env snapshots k u x p :
 DutTrace.legal init env snapshots k ->
 ExDivCommit.instruction x u -> ref_inputs (st snapshots k) u ->
 UValue.write (st snapshots k) x p=Some (DC.expected u).
Proof.
 intros L I X. pose proof (proj1 I) as O.
 rewrite bitSlice_alt in O by lia. unfold bitSlice' in O. rewrite Z.div_1_r in O.
 change (x mod 128 = 51) in O.
 unfold UValue.write. rewrite O,(ExDivCommit.decode _ _ _ I).
 cbn [option_map]. rewrite ExDivCommit.answer,(ExDivAgreement.sampled u _ _ _ _ L X). reflexivity.
Qed.
Lemma singleton xs (z:Z) : In z xs -> (List.length xs <= 1)%nat ->
 xs<>[] /\ forall y, In y xs -> y=z.
Proof.
 destruct xs as [|a [|b xs]];cbn;try tauto;try lia.
 intros [->|[]] _. split;[discriminate|]. intros y [<-|[]]. reflexivity.
Qed.
(* Frame j is the completion bus, S j the PRF writer, S k the checker. *)
Theorem compare b init env snapshots j k u older n :
 selected b -> DutTrace.legal init env snapshots (S k) -> (0<j)%nat ->
 let z:=unit_inst b in let frame:=st snapshots j in
 let tag:=snd (fst (DC.destination u)) in
 let i:=Slots.slot (env (S k)) in
 log env snapshots z j=u::older -> sel frame (done (ctl z))=true ->
 permit frame (bus_port b)=true -> snd (DC.destination u)=true ->
 flag (st snapshots (S j)) PhysicalGuard.running=true ->
 (List.length (ArbResults.results frame tag)<=1)%nat ->
 ExMulRetire.retained env snapshots (S j) k tag ->
 ExDivCommit.instruction (FetchLine.instruction (st snapshots k) i) u ->
 ref_inputs (st snapshots (S k)) u ->
 (69<=n<=70)%nat -> PhysicalEvent.passes (st snapshots (S k)) n.
Proof.
 intros B L J z frame tag i Log Done Perm En Run Unique (T & Nz & Preg & Q) I X R.
 pose proof (ExMulRetire.earlier _ _ _ _ (S j) L ltac:(lia)) as Lj.
 destruct (ExDivAgreement.writeback _ _ _ _ _ B Lj J Done)
   as (v & past & A & _ & _ & _ & Data & _).
 fold z in A. rewrite Log in A. injection A as E _. subst v.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lj)) as [d H].
 assert (P:ArbProducer.carries snapshots j tag (DC.expected u)).
 { unfold ArbProducer.carries. change (flag (fst (snapshots (S j))) PhysicalGuard.running=true) in Run.
   rewrite Run. apply (proj2 (ArbResults.agree d frame _ _ H)).
   exact (singleton _ _ (Data Perm En) Unique). }
 apply (GprData.on_trace _ _ _ _ n L R). intro E.
 unfold GprData.needs. fold i. intros _ y Y.
 rewrite (write _ _ _ _ _ _ _ L I X) in Y. injection Y as <-.
 unfold ArbHistory.produces. fold i in Preg. rewrite Preg,(proj2 (Z.eqb_neq _ _) Nz).
 exists (S j). split;[exact T|]. split;[exact (ArbProducer.write _ _ _ _ P)|].
 intros m M. rewrite <- (ArbHistory.observed_event _ _ _ _ _ (ExMulRetire.earlier _ _ _ _ m L ltac:(lia)) Nz).
 exact (Q m M).
Qed.
End ExDivGpr.

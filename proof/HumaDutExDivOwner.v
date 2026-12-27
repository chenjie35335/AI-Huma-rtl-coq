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
From Huma Require Import HumaDutArbInteger HumaDutExDivGpr HumaDutWbRobSource HumaDutWbRobExclusive HumaDutWbRobRetained
 HumaDutWbRobHistory HumaDutWbRobCommit HumaDutRobDonePhysical HumaDutRobDonePort HumaDutPriority.
Module ExDivOwner.
Import ExDiv ExDivSign ExDivTrans ExDivTrace ExDivRoute ExDivBus ExDivFinal.
Lemma owner init env snapshots j k i idx a :
 DutTrace.legal init env snapshots (S k) -> (j<k)%nat ->
 Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
 WbRobRetained.unallocated snapshots j k idx -> RobPhysical.index (fst (snapshots k)) i=idx ->
 WbRobSource.aligned snapshots k idx a -> Prf.preg (fst (snapshots k)) i <> 0 ->
 Prf.preg (fst (snapshots k)) i=a /\
 forall p, (j<=p<=k)%nat -> flag (fst (snapshots p)) PhysicalGuard.running=true.
Proof.
 intros L J E U D A N.
 destruct (WbRobSource.on_trace _ _ _ _ _ _ _ L J E U D N) as (t & u & S & _ & _ & T & _).
 split;[exact (eq_trans T (eq_sym (A _ _ S)))|].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 rewrite (WbRobRetained.slot_tag d _ _ H C I),D in N.
 assert (M:(idx<128)%nat).
 { rewrite <-D. exact (proj1 (RobPort.coordinates _ _ C I)). }
 intros p B. destruct (Nat.eq_dec p k) as [->|Y].
 - exact (WbRobCommit.running _ _ _ _ K (proj1 (proj2 E))).
 - apply (proj2 (WbRobHistory.tags _ _ _ j k idx K ltac:(lia) M U N));lia.
Qed.
Lemma empty (xs:list Z) : (forall x, In x xs -> False) -> xs=[].
Proof. destruct xs as [|x xs];[reflexivity|]. intro F. exfalso. apply (F x). now left. Qed.
Lemma unique_output snapshots j k a r p x :
 WbRobExclusive.exclusive snapshots j k a r -> (j<=p<k)%nat ->
 In x (ArbResults.results (st snapshots p) a) ->
 p=j /\ x=ArbInteger.result (st snapshots p) r.
Proof.
 intros Unique P V.
 destruct (WbRobExclusive.from_lane _ _ _ _ _ V) as (l1 & r1 & I1 & H1 & E1).
 destruct (Unique p _ _ P I1 H1) as [T U]. subst r1. exact (conj T E1).
Qed.
(* Exclusive dispatch-to-retire ownership suffices. No assumptions about
   PRF data, its tag, held values, or subsequent running flags. *)
Theorem compare b init env snapshots j k u older n :
 selected b -> DutTrace.legal init env snapshots (S k) -> (0<j<k)%nat ->
 let z:=unit_inst b in let frame:=st snapshots j in
 let tag:=snd (fst (DC.destination u)) in
 let idx:=Z.to_nat (fst (fst (DC.destination u))) in
 let i:=Slots.slot (env (S k)) in
 log env snapshots z j=u::older -> sel frame (done (ctl z))=true ->
 permit frame (bus_port b)=true -> snd (DC.destination u)=true ->
 WbRobRetained.unallocated snapshots j k idx -> RobPhysical.index (st snapshots k) i=idx ->
 WbRobSource.aligned snapshots k idx tag -> Prf.preg (st snapshots k) i<>0 ->
 (exists r,WbRobExclusive.exclusive snapshots j k tag r) ->
 ExDivCommit.instruction (FetchLine.instruction (st snapshots k) i) u ->
 ref_inputs (st snapshots (S k)) u ->
 (69<=n<=70)%nat -> PhysicalEvent.passes (st snapshots (S k)) n.
Proof.
 intros B L [J K] z frame tag idx i Log Done Perm En U D Align NZ [r Unique] I X R.
 pose proof (ExMulRetire.earlier _ _ _ _ (S j) L ltac:(lia)) as Lj.
 destruct (ExDivAgreement.writeback _ _ _ _ _ B Lj J Done)
   as (v & past & A & _ & _ & _ & Data & _).
 fold z in A. rewrite Log in A. injection A as E _. subst v.
 pose proof (Data Perm En) as InBus. fold tag frame in InBus.
 apply (ArbProducer.on_trace _ _ _ _ n L R).
 intros Ev _ y Y. rewrite (ExDivGpr.write _ _ _ _ _ _ _ L I X) in Y. injection Y as <-.
 destruct (owner _ _ _ _ _ _ _ _ L K Ev U D Align NZ) as [Preg Run].
 unfold ArbProducer.delivers. rewrite Preg.
 assert (N:tag<>0) by (rewrite <- Preg;exact NZ).
 rewrite (proj2 (Z.eqb_neq _ _) N).
 exists (S j). split;[exact K|]. split.
 - unfold ArbProducer.carries. rewrite (Run (S j) ltac:(lia)).
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lj)) as [d H].
   apply (proj2 (ArbResults.agree d frame _ _ H)). split.
   + intro Empty. rewrite Empty in InBus. contradiction.
   + intros x BusX.
     pose proof (proj2 (unique_output _ _ _ _ _ j _ Unique ltac:(lia) BusX)) as E1.
     pose proof (proj2 (unique_output _ _ _ _ _ j _ Unique ltac:(lia) InBus)) as E2.
     exact (eq_trans E1 (eq_sym E2)).
 - intros p P. unfold ArbProducer.preserves. rewrite (Run (S p) ltac:(lia)). left.
   destruct (Frame.at_edge _ _ _ _ (ExMulRetire.earlier _ _ _ _ p L ltac:(lia))) as [d H].
   apply (proj2 (ArbResults.quiet _ _ _ H)).
   apply empty. intros x V.
   pose proof (proj1 (unique_output _ _ _ _ _ p _ Unique ltac:(lia) V)). lia.
Qed.
End ExDivOwner.

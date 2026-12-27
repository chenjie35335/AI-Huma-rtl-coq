From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutChecker HumaDutReadTrace HumaDutReadRoute HumaDutFrame HumaDutPriority
 HumaDutRetire HumaDutRetirement HumaDutRefinement HumaDutTrapOrigin HumaDutTrapAgreement
 HumaDutIrqCoverage HumaDutTrapNextEpc HumaDutSlots HumaDutEdgeRetire HumaDutEdge
 HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutResetWindow HumaDutResetOffers
 HumaDutResetFifth HumaDutResetSafety HumaDutValidation HumaDutEnvironment HumaDutExistence.
From Huma Require Import HumaDutArithmeticRoute HumaDutStoreDecoded HumaDutArithmeticProducer HumaDutArithmetic HumaDutCsrNormalMasks HumaDutCsrRoute.
From Huma Require Import HumaDutOrdinaryEntry HumaDutMatchSource HumaDutMatchFront
 HumaDutGprPositiveLookup HumaDutMatchRobPath HumaDutGprOriginCommit HumaDutSequential.
From Huma Require Import HumaDutFaultStore HumaDutFaultPage HumaDutFetchValid HumaDutIrqWinner HumaDutBus.
From Huma Require Import HumaDutCsrPathExact HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutCsrIrq.
From Huma Require Import HumaDutFrontOrigin HumaDutFrontSweep HumaDutSharedIssue.
From Huma Require Import HumaDutFrontTranslation.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA
 HumaDutLoadHistory HumaDutStqProtocol HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineStore HumaDutPipelineWidth HumaDutPipelineArithmetic.
From Huma Require Import HumaDutPipelineControl HumaDutPipelineFlow.
Module CheckerOnly.
Import Refinement.
(* The generated CheckerWithAction has 71 groups. None of the adapter
   diagnostics are hypotheses of this theorem. *)
Lemma age start env s k :
 DutTrace.legal start env s k -> PhysicalGuard.active (fst (s k)) ->
 Validation.warm env k 5.
Proof.
 intros L A. destruct (Validation.window _ _ _ _ 5 L) as [H|[j [J Z]]];[exact H|].
 exfalso. destruct (Validation.age4 _ _ _ _ L A) as [_ R].
 destruct (le_dec k (j+4)) as [B|B].
 - discriminate (Retire.unique _ _ _ _ _ (R j ltac:(lia)) Z).
 - replace k with (S (S (S (S (S j))))) in * by lia.
   exact (ResetFifth.disabled _ _ _ _ L Z A).
Qed.
Definition irq_history (env:nat->State) (snapshots:nat->IFF) j :=
  let old := fst (snapshots j) in let m := TrapNextIrq.replay snapshots j in
  CsrIrq.taken old = true /\
  (TrapNextAdmits.discipline snapshots j \/ TrapNextAdmits.routes old (fst m) (snd m)) /\
  (TrapNextAdmits.distinct (fst m) \/ TrapNextAdmits.no_tie old) /\
  TrapNextVector.configured snapshots j /\ TrapNextEpc.aligned (fst (snapshots (S j))) /\ CsrPathExact.stable env snapshots j.
Definition ordinary env s j i :=
 Bus.word (fst (s j)) 89879=0 /\ IrqWinner.admits (fst (s j)) /\
 (((FaultStore.safe (fst (s j)) (fst (s (S j))) i /\ (StoreDecoded.packet env s j i \/ StoreDecoded.issued env s j i)) \/
   (FetchValid.fault (fst (s j)) i=false /\ (GprPositiveLookup.encoding (Sequential.fetch env s j i) /\ FrontRetired.matching env s j i) /\
    ((ArithmeticRoute.delivery env s j i /\
       (bitSlice (Sequential.fetch env s j i) 7 12=0 -> SharedIssue.origin env s j i)) \/
     (Arithmetic.value_ok env s j i /\ SharedIssue.origin env s j i)))) /\
  FrontTranslation.contract env s j /\
  CsrPathExact.required env s j i).
(* One physical instruction and one issue history feed the checker and both
   functional paths. The memory obligations do not repeat the FTQ proof. *)
Definition pipeline env s j i :=
 let old:=fst (s j) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 Bus.word old 89879=0 /\ IrqWinner.admits old /\
 StqFastTypeQNoA.rv32im s j /\
 FrontTranslation.memory env s j /\
 CsrPathExact.required env s j i /\
 ((StqProtocol.stores (LoadHistory.key x)=true /\ FaultStore.safe old (fst (s (S j))) i /\
   PipelineStore.inputs env s j i x) \/
  (GprPositiveLookup.encoding x /\ FetchValid.fault old i=false /\
   (ArithmeticRoute.delivery env s j i \/ PipelineArithmetic.supply env s j i \/ Arithmetic.value_ok env s j i \/ PipelineArithmetic.final_data s j i x))).
Theorem aligned start env s j :
 DutTrace.legal start env s (S j) ->
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 pipeline env s j i -> ordinary env s j i.
Proof.
 intros L i E (F&A&N&Mem&C&Op).
 pose (x:=GprOriginMatch.insn (GprOrigin.source s j i)). fold x in Op.
 assert (H:SharedIssue.history env s j) by (exact (FrontRetired.history _ _ _ _ (DutEdge.previous _ _ _ _ L) N)).
 pose proof (FrontRetired.active _ _ _ _ L E H) as Route.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W.
 fold i x in W. rewrite W in Op.
 assert (M:FrontRetired.matching env s j i) by
  (left;exact (proj1 (FrontRetired.reduce _ _ _ _ i (DutEdge.previous _ _ _ _ L) Route))).
 split;[exact F|]. split;[exact A|]. split;[|exact (conj (or_intror (conj (or_intror Route) Mem)) C)].
 destruct Op as [(O&Safe&Data)|(K&Page&Data)].
 - left. split;[exact Safe|]. right. exact (conj O (conj M (or_intror (conj N Data)))).
 - right. split;[exact Page|]. split;[exact (conj K M)|].
   destruct Data as [D|[D|[D|D]]].
   + left. exact (conj D (fun _=>or_intror H)).
   + left. split;[|exact (fun _=>or_intror H)].
     refine (PipelineArithmetic.delivered _ _ _ _ L N E _ D).
     rewrite <-W in K. exact (conj F (conj A (conj Mem (conj Page K)))).
   + right. exact (conj D (or_intror H)).
   + right. split;[|exact (or_intror H)].
     refine (PipelineArithmetic.readback _ _ _ _ L N E _ D).
     rewrite <-W in K. exact (conj F (conj A (conj Mem (conj Page K)))).
Qed.
Definition requirements (env:nat->State) (s:nat->IFF) k :=
 forall j, S j=k -> Validation.warm env k 5 ->
 let st:=fst (s j) in let i:=Slots.slot (env k) in
 Priority.event (env j) (env k) st i ->
 RobProgress.transition st (fst (s k)) i ->
 IrqCoverage.sufficient (env j) st \/ irq_history env s j \/
 (ordinary env s j i \/ pipeline env s j i) \/ PipelineControl.report env s j i \/ PipelineFlow.report env s j i \/ (contract env s j i /\ TrapOrigin.clear s j).
Theorem check start env s k :
 DutTrace.legal start env s k -> requirements env s k ->
 PhysicalChecker.checked (fst (s k)).
Proof.
 intros L A. destruct k as [|j].
 - apply (Retirement.on_trace _ _ _ _ L). intros n E;discriminate E.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (ReadTrace.active_dec _ _ H) as [B|N];[|exact (PhysicalGuard.disabled _ _ _ _ L N)].
   pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as Event.
   destruct (A j eq_refl (age _ _ _ _ L B) Event (proj1 (RobProgress.event _ _ _ _ _ L Event)))
     as [I|[(T & D & N & V & P & S0)|[Path|[(R&W&X&S0)|[Flow|[C G]]]]]].
   + exact (IrqCoverage.all_ports _ _ _ _ L I).
   + exact (proj2 (CsrPathExact.interrupt _ _ _ _ L Event T D N V) (conj P S0)).
   + assert (Ready:ordinary env s j (Slots.slot (env (S j)))).
     { destruct Path as [D|D];[exact D|exact (aligned _ _ _ _ L Event D)]. }
     destruct Ready as [F [Adm [O [Walk SH]]]].
     destruct (OrdinaryEntry.quiet _ _ _ _ L Event F Adm) as [T R].
     destruct (FrontTranslation.reduce _ _ _ _ L Walk) as [Src W].
     pose proof (proj2 (CsrPathExact.bridge _ _ _ _ L Event) SH) as S.
     assert (Z:Bus.word (fst (s (Datatypes.S j))) 99521=0).
     { destruct O as [[Safe [P|P]]|[Page [[K _] _]]].
       1,2: exact (proj2 (FaultStore.clear _ _ _ _ L Event W R (proj1 P)) Safe).
       exact (proj2 (FaultPage.arithmetic _ _ _ _ L Event W R K) Page). }
     pose (wrap:=fun (P:Prop) (p:P)=>conj T (conj R (conj Z (conj F (conj Src p))))).
     destruct O as [[_ [Store|Issued]]|[_ [[Enc Match] [[Delivery Zero]|[Data Cons]]]]].
     * exact (StoreDecoded.checker _ _ _ _ L Event (wrap _ Store) W S).
     * pose proof (StoreDecoded.issued_packet _ _ _ _ L Event T R Z Issued) as Packet.
       exact (StoreDecoded.checker _ _ _ _ L Event (wrap _ Packet) W S).
     * pose proof (ArithmeticRoute.origin _ _ _ _ L Event Delivery
         (fun r=>SharedIssue.consistent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (Zero r))) as Cons.
       exact (ArithmeticRoute.checker _ _ _ _ L Event (wrap _ (conj Enc (conj (FrontRetired.agreement _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Match) Cons))) Delivery W S).
     * exact (Arithmetic.checker _ _ _ _ L Event (wrap _ (conj Enc (conj (FrontRetired.agreement _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Match)
         (SharedIssue.consistent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Cons)))) Data W S).
   + exact (PipelineControl.checker _ _ _ _ L Event R W X S0).
   + exact (PipelineFlow.checker _ _ _ _ L Event Flow).
   + apply (Retirement.on_trace _ _ _ _ L). refine (reduce _ _ _ _ L _ _).
     * intros n E. injection E as ->. intros. exact C.
     * intros n E. injection E as ->. pose proof (DutEdge.previous _ _ _ _ L) as P.
       exact (proj1 (TrapAgreement.on_trace _ _ _ _ P)
        (proj2 (TrapOrigin.diagnostic _ _ _ _ P) (fun _=>G))).
Qed.
Theorem reset_window start env s k :
 DutTrace.legal start env s k ->
 ((k<=5)%nat \/ exists t,(t<=k<=t+5)%nat /\ DutTrace.signal (env t) reset_n_id 1 0) ->
 ~PhysicalGuard.active (fst (s k)) /\ PhysicalChecker.checked (fst (s k)).
Proof.
 intros L C. assert (N:~PhysicalGuard.active (fst (s k))).
 { intro A. destruct (age _ _ _ _ L A) as [K R]. destruct C as [B|[t [B Z]]];[lia|].
   discriminate (Retire.unique _ _ _ _ _ (R t B) Z). }
 exact (conj N (PhysicalGuard.disabled _ _ _ _ L N)).
Qed.
Theorem execution start env : exists s,forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env s k) /\
 (DutEnvironment.admissible start env k -> requirements env s k ->
  Forall (DutTrace.guarded (fst (s k))) (List.concat checker_ports)).
Proof.
 destruct (DutExistence.legal_iff start env) as [s E].
 exists s. intro k. destruct (E k) as [B _]. split;[exact B|].
 intro A. exact (check _ _ _ _ (proj1 B A)).
Qed.
End CheckerOnly.

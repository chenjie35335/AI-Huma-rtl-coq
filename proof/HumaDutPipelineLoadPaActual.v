From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbOwner
 HumaDutNpcDeepLoadTlbPriority HumaDutNpcDeepLoadTlbRecord HumaDutPipelineDelivery
 HumaDutPipelineLoadPaMatch HumaDutPipelineLoadPaWire HumaDutPipelineLoadPaMode
 HumaDutExLoadAgIssue HumaDutPipelineLoadPaAccept HumaDutPipelineLoadEffective HumaDutLdOwnerRead.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadField HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadFieldReference HumaDutPipelinePulseFinal HumaDutPipelineLoadPfFinal HumaDutLdEnable
 HumaDutCsrIrq HumaDutExLoadAgFinal HumaDutPipelineLoadExact HumaDutLoadAddress HumaDutLdTrace HumaDutLdStep
 HumaDutExLoadResolve HumaDutExLoadFields.
From Huma Require Import HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaStep HumaDutPipelineLoadNormalCache
 HumaDutPipelineStorePhysical HumaDutNpcDeepLdIqLsuTlMux.
From Huma Require Import HumaDutMemAlign HumaDutWalkNext HumaDutPtwNextRefFault HumaDutLoadCore.
Module PipelineLoadPaActual.
Definition page old i v:=
 if StqStaMode.direct old then v else
 if PtwRefFault.table (bitSlice (WalkNext.data old i) 65 97) then bitSlice v 0 12 else bitSlice v 0 22.
Lemma same_page old i v w:PipelineStorePhysical.compose old i v=PipelineStorePhysical.compose old i w <->
 page old i v=page old i w.
Proof.
 unfold PipelineStorePhysical.compose,page. cbv zeta.
 destruct (StqStaMode.direct old);[reflexivity|].
 destruct (PtwRefFault.table _);split;intro Eq;try now rewrite Eq.
 - apply (f_equal (fun z=>z mod 2^12)) in Eq. cbv beta in Eq.
   rewrite !MemAlign.lower in Eq by lia.
   rewrite (Z.mod_small (bitSlice v 0 12) (2^12) (bitSlice_bounds 0 12 v)),
     (Z.mod_small (bitSlice w 0 12) (2^12) (bitSlice_bounds 0 12 w)) in Eq. exact Eq.
 - apply (f_equal (fun z=>z mod 2^22)) in Eq. cbv beta in Eq.
   rewrite !MemAlign.lower in Eq by lia.
   rewrite (Z.mod_small (bitSlice v 0 22) (2^22) (bitSlice_bounds 0 22 v)),
     (Z.mod_small (bitSlice w 0 22) (2^22) (bitSlice_bounds 0 22 w)) in Eq. exact Eq.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Let va:=PipelineLoadEffective.address env s j.
Let report:=bitSlice (LdTrace.report old i) 38 70.
Lemma actual k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 report=PipelineStorePhysical.compose old i (PipelineLoadPaVa.current (fst(s k)) q).
Proof.
 intros Fin. intro q. pose proof Fin as Fin0.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }
 fold q in Pa,D.
 pose proof (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ Fin0) as Contract.
 pose proof (proj1 (ExLoadAgFinal.retire _ _ _ _ _ _ _ P ltac:(lia) B K Contract)) as PA.
 unfold report,old. rewrite (proj1 (ExLoadFields.on_trace _ _ _ _ _ P B)),PA.
 change (snd (PipelineLoadPaStep.result (fst(s k)) q)=PipelineStorePhysical.compose old i (PipelineLoadPaVa.current (fst(s k)) q)).
 pose proof (PipelineLoadPf.by_opcode _ _ _ _ k b L E N Tr (StqFastTypeStore.load_opcode _ K) Fin0) as No.
 pose proof (PipelineLoadReturned.valid init env s k _ b Lk NK
   (proj1 (bitSlice_bounds 27 34 _)) (proj1 (proj2 Fin0)) No) as Valid.
 pose proof (DutEdge.previous _ _ _ _ Lk) as Pk.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Pk (proj1(proj2 Fin0))) as [Q X].
 fold q in Q,X,Valid. rewrite Tag in X.
 rewrite (PipelineLoadPaVa.retained _ _ _ _ _ _ _ Pk Q Pa).
 destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ Pk Q Pa) as [[Empty _]|[p [Last _]]].
 { unfold PipelineLoadPaStep.result in Empty. rewrite Valid in Empty. discriminate. }
 rewrite (PipelineLoadPaHistory.latest _ _ _ _ _ _ _ _ Pk Q Pa Last).
 apply (PipelineLoadPaRoute.returned _ _ _ _ _ _ _ _ _ _ Pk ltac:(intros t u R;apply NA;lia) Q Pa Last).
   pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as Resident.
   pose proof (NpcDeepStaTlbStable.stable _ _ _ _ _ p _ P Resident ltac:(destruct Pa as [_ [Age _]];destruct Last as [U0 _];lia)) as Mode.
   fold old in Mode.
   destruct (StqStaMode.direct old) eqn:Dir.
   { intros lane _ _. rewrite Mode. split;[intro;exact Dir|discriminate]. }
 pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as C.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot. fold i in Slot.
 assert (Range:(0<p<j)%nat) by (destruct Pa as (_&Time&_);destruct Last as [Z _];lia).

 intros lane Win Ok. split;[congruence|]. intro B0.
 destruct (proj1 Win) as [Y Z].
 set (u:=(lane-14)%nat).
 assert (Bound:(u<4)%nat) by (unfold u;lia).
 assert (Id:lane=NpcDeepLoadTlbLane.path_at u) by (unfold NpcDeepLoadTlbLane.path_at,u;lia).
 rewrite Id in Win,Ok|-*.
 pose proof (NpcDeepLoadTlbPriority.unique init env s j k q h m n a p i u P NA ltac:(lia) Q Pa X A C Tag Last Bound Win Ok) as Unique.
 pose proof (proj2 (PipelineLoadFieldReference.safe _ _ _ _ L E N Tr Arb K)) as Permit. fold i old in Permit.
 apply (NpcDeepLoadTlbRecord.translated init env s j i p u _ P Slot Range Bound Ok Permit Dir B0).
 + exact (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ Pk
    ltac:(intros y z G;apply NA;lia) Q Pa (proj1 Last) (proj1 Win) (proj1(proj2 Win))).
 + exact (NpcDeepLoadTlbOwner.assigned _ _ _ _ _ p u P Slot (proj2 Range) Bound Ok Permit Dir Unique).
Qed.
Lemma offset k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 PipelineLoadField.address env s j ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 word (fst(s k)) (LdOwnerRead.ff q 21) mod 4=va mod 4.
Proof.
 intros Fin Addr q. unfold PipelineLoadField.address in Addr.
 rewrite (PipelineLoadFieldReference.address _ _ _ _ L E N Tr Arb K) in Addr.
 change (report=PipelineStorePhysical.compose old i va) in Addr. rewrite (actual _ _ Fin) in Addr.
 rewrite <- (PipelineLoadNormalCache.offset old i va),<-Addr,PipelineLoadNormalCache.offset.
 unfold PipelineLoadPaVa.current. rewrite PipelineLoadNormalCache.low. reflexivity.
Qed.
Definition page_match:=forall k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 page old i (PipelineLoadPaVa.current (fst(s k)) q)=page old i va.
Theorem exact:PipelineLoadField.address env s j <-> page_match.
Proof.
 unfold PipelineLoadField.address.
 rewrite (PipelineLoadFieldReference.address _ _ _ _ L E N Tr Arb K).
 change (report=PipelineStorePhysical.compose old i va <-> page_match).
 split.
 - intros H k b Fin. rewrite (actual _ _ Fin) in H. exact (proj1 (same_page _ _ _ _) H).
 - intro H. destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&Fin).
   rewrite (actual _ _ Fin). exact (proj2 (same_page _ _ _ _) (H k b Fin)).
Qed.
End Report.
End PipelineLoadPaActual.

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
Module PipelineLoadFieldMapped.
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
Lemma sampled:~PipelineLoadFieldOperand.changed env s j -> PipelineLoadPaRoute.supplied env s j.
Proof.
 intro Rs.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&Fin).
 destruct (PipelineLoadFieldOperand.source _ _ _ _ L E N0 Tr K k b Fin Rs) as (Tag&h&m&a&Pa&A&Fn&VA).
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 fold i old n in Tag,A. fold old i in Fin.
 exists k,b,(S h),a. split;[exact Fin|]. split;[exact Pa|]. split;[exact Fn|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 Fin) as T.
 split.
 - pose proof (PipelineLoadPf.by_opcode _ _ _ _ k b L E N Tr (StqFastTypeStore.load_opcode _ K) Fin) as No.
   refine (PipelineLoadReturned.valid init env s k _ b (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia))
     ltac:(intros u m0 T0;apply NA;lia) _ (proj1 (proj2 Fin)) No).
   exact (proj1 (bitSlice_bounds 27 34 _)).
 - split;[exact VA|]. intros p Last.
   pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as Resident.
   pose proof (NpcDeepStaTlbStable.stable _ _ _ _ _ p _ P Resident ltac:(destruct Pa as [_ [U _]];destruct Last as [U0 _];lia)) as Mode.
   fold old in Mode.
   destruct (StqStaMode.direct old) eqn:D.
   { intros l _ _. rewrite Mode. split;[intro;exact D|discriminate]. }
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as Pk.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Pk (proj1(proj2 Fin))) as [Q X].
 fold q in Q,X. rewrite Tag in X.
 pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as C.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot. fold i in Slot.
 assert (Range:(0<p<j)%nat) by (destruct Pa as (_&Time&_);destruct Last as [Z _];lia).

 intros l W V. split;[congruence|]. intro B.
 destruct (proj1 W) as [Y Z].
 set (u:=(l-14)%nat).
 assert (U:(u<4)%nat) by (unfold u;lia).
 assert (Id:l=NpcDeepLoadTlbLane.path_at u) by (unfold NpcDeepLoadTlbLane.path_at,u;lia).
 rewrite Id in W,V|-*.
 pose proof (NpcDeepLoadTlbPriority.unique init env s j k q h m n a p i u P NA ltac:(lia) Q Pa X A C Tag Last U W V) as Unique.
 pose proof (proj2 (PipelineLoadFieldReference.safe _ _ _ _ L E N Tr Arb K)) as Permit. fold i old in Permit.
 apply (NpcDeepLoadTlbRecord.translated init env s j i p u _ P Slot Range U V Permit D B).
 + rewrite <-VA. exact (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ Pk
    ltac:(intros y z G;apply NA;lia) Q Pa (proj1 Last) (proj1 W) (proj1(proj2 W))).
 + exact (NpcDeepLoadTlbOwner.assigned _ _ _ _ _ p u P Slot (proj2 Range) U V Permit D Unique).
Qed.
Lemma supplied:~PipelinePulseFinal.witness env s j -> PipelineLoadPaRoute.supplied env s j.
Proof. intros No. apply sampled. intro W. exact (No (PipelineLoadFieldOperand.original _ _ _ W)). Qed.
Theorem fields:~PipelineLoadFieldOperand.changed env s j -> PipelineLoadExact.fields env s j.
Proof.
 intro C.
 destruct (PipelineLoadPaRoute.issued _ _ _ _ L N (sampled C)) as (k&b&u&a&p&F0&A&Fn&Y&D).
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct F0;lia)) as P.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 F0))) as [Q _].
 pose proof (PipelineLoadPaHistory.latest _ _ _ _ _ _ _ _ P Q A Y) as V.
 assert (T:ExLoadAgFinal.contract s j i (LoadAddress.address st) (LoadHistory.key x)).
 { exists k,b,u,a. split;[exact F0|]. split;[|exact (conj A Fn)].
   unfold st. rewrite (PipelineLoadFieldReference.address _ _ _ _ L E N Tr Arb K).
   exact (eq_trans (f_equal (@snd Z Z) V) D). }
 pose proof (DutEdge.previous _ _ _ _ L) as L0.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 destruct (ExLoadFields.on_trace _ _ _ _ i L0 J) as [R [W _]]. fold old in R,W.
 unfold PipelineLoadExact.fields. fold old i x st. rewrite R,W.
 exact (ExLoadAgFinal.retire _ _ _ _ _ _ _ L0 ltac:(destruct F0;lia) J K T).
Qed.
Theorem zero:bitSlice x 15 20=0 -> PipelineLoadExact.fields env s j.
Proof.
 intro Z. apply fields. intros (k&b&h&a&m&l&_&NZ&_).
 unfold AddMove.version in NZ. fold i x old in NZ. rewrite Z,Z.eqb_refl in NZ. contradiction.
Qed.
Theorem precise : PipelineLoadExact.fields env s j <->
 (PipelineLoadFieldOperand.changed env s j -> PipelineLoadField.address env s j).
Proof.
 rewrite (PipelineLoadField.fields _ _ _ _ L E N Tr K).
 split;[auto|intro P].
 unfold PipelineLoadField.address in *.
 destruct (Z.eq_dec (bitSlice (LdTrace.report old i) 38 70) (LoadAddress.address st)) as [D|D];[exact D|].
 exfalso. apply D. exact (proj1 (fields (fun W=>D (P W)))).
Qed.
Lemma recover:(PipelineLoadFieldOperand.changed env s j -> PipelineLoadField.address env s j) ->
 PipelineLoadField.address env s j.
Proof.
 intro H. exact (proj1 (PipelineLoadField.fields _ _ _ _ L E N Tr K) (proj2 precise H)).
Qed.
Theorem simplify : PipelineLoadExact.fields env s j <->
 (PipelinePulseFinal.witness env s j -> PipelineLoadField.address env s j).
Proof.
 rewrite precise. split;[intros H _;exact (recover H)|].
 intros H W. exact (H (PipelineLoadFieldOperand.original _ _ _ W)).
Qed.
End Report.
End PipelineLoadFieldMapped.

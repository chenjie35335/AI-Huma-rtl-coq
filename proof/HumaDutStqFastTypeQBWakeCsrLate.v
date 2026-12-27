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
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulStep HumaDutExMulInsert HumaDutExMulReady HumaDutExMulComplete HumaDutExMulAccept HumaDutExMulIdle HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldCarry0 HumaDutStqFastTypeQBHeldPush0 HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotFields HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer HumaDutCsrPathResult
 HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldStage
 HumaDutMatchDecodeBus HumaDutRobDoneGrant HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrConflict HumaDutStqFastTypeQBWakeCsrOrigin
 HumaDutStqFastTypeQBHeldUnit0 HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBWakeClass HumaDutStqFastTypeQBWakePlans.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrRecent HumaDutStqFastTypeQBWakeCsrWindow
 HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutNpcDeepLdIqReturn HumaDutStqFastTypeQPlain
 HumaDutRobDoneBase HumaDutStqDataTag HumaDutCsrPathRowLaunch HumaDutCsrPathRowIssue
 HumaDutStqFastTypeQBHeldSpan HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow
 HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType HumaDutCsrPathRowHistory.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrLive.
Module StqFastTypeQBWakeCsrLate.
Import MatchDecodeBus CsrPathRowLaunch StqDataTag StqFastTypeQBWakeCsrConflict
 StqFastTypeQBWakeCsrRecent StqFastTypeQBWakeCsrLive CsrNormalSlotMux CsrNormalSlotHistory.
Definition risk (env:nat->State) (s:nat->IFF) p :=
 exists q,(0<q)%nat /\ powered (env q)=true /\ flag (fst(s q)) 52741=true /\
  (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)).
Lemma actual init env s p :
 DutTrace.legal init env s p -> (0<p)%nat -> ~risk env s p -> available (fst(s p)).
Proof.
 destruct p as [|p];[lia|]. intros L P N.
 split.
 - destruct (flag (fst(s(S p))) 52738) eqn:M;[|reflexivity].
   destruct (StqFastTypeQBWakeCsrRecent.prior _ _ _ _ L M) as [B Y]. exfalso. apply N. exists p.
   exact (conj B (conj (current _ _ _ _ L M) (conj Y (or_introl eq_refl)))).
 - destruct (flag (fst(s(S p))) 52753) eqn:A;[|auto].
   destruct (flag (fst(s(S p))) 56672) eqn:M;[|auto].
   destruct (both _ _ _ _ L A M) as [B [Y V]]. destruct p as [|p];[lia|].
   pose proof (DutEdge.previous _ _ _ _ L) as Lp.
   destruct (StqFastTypeQBWakeCsrRecent.prior _ _ _ _ Lp Y) as [K X].
   exfalso. apply N. exists p.
   exact (conj K (conj (current _ _ _ _ Lp Y) (conj X (or_intror (conj eq_refl V))))).
Qed.
Lemma delay init env s p t :
 DutTrace.legal init env s p -> StqFastTypeQPlain.no_atomic s p ->
 (S t<p)%nat -> Done.count (fst(s(S t)))=0 -> powered (env(S t))=true ->
 risk env s p -> exists q,(S t<q<p)%nat /\ flag (fst(s q)) 52741=true /\
  (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)).
Proof.
 intros L N T B X (q&Q&R&M&A).
 assert (K:(0<q<p)%nat) by (destruct A as [E|[E _]];lia).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [d H].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 52741 509 439) (ReadZero.L 52775 507 242)
   (ReadZero.L 52740 402 350) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) M)) as E.
 destruct (StqFastTypeQBWakeCsrLive.issued _ _ _ _ _ O L N K ltac:(lia) R E) as [Y W].
 exists q. split;[|auto].
 destruct (Nat.lt_ge_cases (S t) q);[lia|]. exfalso.
 destruct (Nat.eq_dec (S t) q) as [<-|D];[lia|].
 assert (Z:q=t) by (destruct A as [A|[A _]];lia). subst q. specialize (W X). lia.
Qed.
Definition safe s p := forall t m,CsrPathRowIssue.route s t m p O -> (S(S t)<p)%nat ->
 forall q,(S t<q<p)%nat -> (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)) ->
 flag (fst(s q)) 52741=false.
Theorem priority init env s j v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> (0<j)%nat ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 safe s (last_load s j) ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L N B G X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H (StqFastGate.grant24 _ _ _ H G)) as V.
 destruct (StqFastTypeQBWakeCsrWindow.slice _ _ _ _ L B V) as [[K PJ] P].
 refine (StqFastTypeQBWakeCsrOrigin.clear _ _ _ _ v L B _ G).
 apply (actual _ _ _ _ P K). intro Y.
 destruct (CsrNormalSlotHistory.past _ _ _ _ L ltac:(lia) V) as [_ [Load _]].
 set (p:=last_load s j) in *.
 destruct (Frame.at_edge _ _ _ _ P) as [e D].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ D)) Load) as E.
 destruct (CsrPathRowIssue.issued _ _ _ _ O P K ltac:(lia)
    (proj1 (proj1 (andb_true_iff _ _) E))) as (t&m&W&U&A&_&Run).
 pose proof W as (i&Z&_). pose proof (proj1 (proj1 Z)) as T.
 destruct (CsrPathSerialType.sent _ _ _ t m p P ltac:(lia) (proj1 A)
    (fun q V=>proj2 (proj2 (Run q V))) U Load) as [Op _].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) P ltac:(lia))) as [f J].
 pose proof (proj1 (CsrPathSerialFirst.first _ _ J _ A Op)) as Empty.
 assert (N0:StqFastTypeQPlain.no_atomic s p) by (intros q h I;apply N;lia).
 destruct (delay _ _ _ _ t P N0 ltac:(lia) Empty (proj1 (Run (S t) ltac:(lia))) Y) as (q&Q&M&C).
 rewrite (X t m W ltac:(lia) q Q C) in M. discriminate.
Qed.
End StqFastTypeQBWakeCsrLate.

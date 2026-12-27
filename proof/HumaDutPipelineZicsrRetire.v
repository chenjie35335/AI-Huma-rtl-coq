From Huma Require Import HumaDutPipelineZicsrFetch.
From Huma Require Import HumaDutPipelineZicsrSide.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrTop HumaDutPipelineZicsrBanks
 HumaDutPipelineZicsrStale HumaDutPipelineZicsrPermit HumaDutCsrPathBundle.
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrNormalImmediate HumaDutCsrNormalReadResult.
From Huma Require Import HumaDutPipelineZicsrPending.
From Huma Require Import HumaDutCsrPathPermit HumaDutCsrPathAccess.
From Huma Require Import HumaDutPipelineZicsrEnable.
From Huma Require Import HumaDutPipelineZicsrEpc HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrVector HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineStatusDelta HumaDutPipelineStatusWrite.
From Huma Require Import HumaDutPipelineZicsrReturn.
From Huma Require Import HumaDutPipelineZicsrReadOnly.
From Huma Require Import HumaDutPipelineZicsrWideTrap HumaDutPipelineZicsrWideBank HumaDutPipelineWideMasks.
Module PipelineZicsrRetire.
Definition wide st x:=(bitSlice (word st 232775) 30 32=?2) && negb (CsrNormalImmediate.command x=?1).
Lemma narrow st x:(CsrNormalImmediate.command x<>1 -> CsrNormalReadResult.rv32 st) -> wide st x=false.
Proof.
 unfold wide,CsrNormalReadResult.rv32. destruct (Z.eqb_spec (CsrNormalImmediate.command x) 1) as [X|X].
 - rewrite andb_false_r. reflexivity.
 - intro R. rewrite (proj2 (Z.eqb_neq _ _) (R X)). reflexivity.
Qed.
Definition adjusted pins old a:=
 PipelineZicsrWideBank.agrees old a /\ PipelineZicsrWideTrap.matches old a /\
 PipelineWideMasks.ok33 old a /\ PipelineWideMasks.ok38 old a /\ PipelineWideMasks.ok37 pins old a.
Definition masks old st a:=
 (a=0x302 -> PipelineZicsrDelegate.warl old) /\
 (a=0x305 -> Z.testbit (word old 323818) 1=Z.testbit (word old 235475) 1) /\
 (a=0x300 \/ a=0x100 -> PipelineStatusDelta.agrees (a=?0x300) (word old 235490) (word old 323818)) /\
 PipelineZicsrEpc.matches old st a.
Lemma inactive old st a:a<>0x302 -> a<>0x305 -> a<>0x341 -> a<>0x141 -> a<>0x300 -> a<>0x100 -> masks old st a.
Proof. unfold masks,PipelineZicsrEpc.matches. tauto. Qed.
Definition pending x:=(bitSlice x 20 32=?0x344)||(bitSlice x 20 32=?0x144).
Lemma classify a : In a PipelineSeipKnownBus.addresses ->
 ((a=?0x344)||(a=?0x144))=false -> CsrPathAccess.ro a=false ->
 PipelineZicsrBanks.plain a \/ a=0x304 \/ a=0x104.
Proof.
 assert (Table:forallb (fun v=> ((v=?0x344)||(v=?0x144)) || CsrPathAccess.ro v ||
    existsb (Z.eqb v) PipelineZicsrSide.targets || (v=?0x304) || (v=?0x104))
    PipelineSeipKnownBus.addresses=true) by (vm_compute;reflexivity).
 intros A P R. pose proof (proj1 (forallb_forall _ _) Table a A) as F.
 cbn beta in F. rewrite P,R,!orb_false_l,!orb_true_iff,!Z.eqb_eq in F.
 destruct F as [[F|F]|F];[|tauto|tauto]. apply existsb_exists in F as (b&I&V).
 apply Z.eqb_eq in V. subst b. left. exact I.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition operation:=
 Priority.event (env j) (env(S j)) old i /\ LdEnable.trap old=false /\
 CsrPathRequest.candidate x=true /\
 (PipelineZicsrPermit.normal env s j -> In (bitSlice x 20 32) PipelineSeipKnownBus.addresses).
Definition injection:=if CsrPathRequest.write x then
 (if wide st x then adjusted (env j) old (bitSlice x 20 32) else if pending x then PipelineZicsrPending.synchronized (env j) old x
 else PipelineZicsrSide.kept old (bitSlice x 20 32) /\ masks old st (bitSlice x 20 32) /\ Seip.stable (env j) old)
 else PipelineZicsrReadOnly.agrees env s j.
Definition agreement:=PipelineZicsrPermit.normal env s j /\ injection /\ PipelineZicsrReturn.returned env s j /\ PipelineZicsrFetch.matches old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma fields (E:Priority.event (env j) (env(S j)) old i) (T:LdEnable.trap old=false)
 (Arb:CsrIrq.arbitration old st) (K:CsrPathRequest.candidate x=true)
 (A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses) (C:CsrPathRequest.write x=true)
 (Width:CsrNormalImmediate.command x<>1 -> CsrNormalReadResult.rv32 st):
 PipelineZicsrSide.special st (bitSlice x 20 32) <-> masks old st (bitSlice x 20 32).
Proof.
 pose proof (PipelineZicsrDelegate.medeleg _ _ _ _ L E N T Arb K A C Width) as Me.
 pose proof (PipelineZicsrDelegate.mideleg _ _ _ _ L E N T Arb K A C Width) as Mi.
 pose proof (PipelineZicsrVector.mtvec _ _ _ _ L E N T Arb K A C Width) as Vec.
 pose proof (PipelineZicsrEpc.actual _ _ _ _ L E N T Arb K A C Width 39%nat CsrNormalPins.csr39 ltac:(lia) eq_refl eq_refl) as Mep.
 pose proof (PipelineZicsrEpc.actual _ _ _ _ L E N T Arb K A C Width 47%nat CsrNormalPins.csr47 ltac:(lia) eq_refl eq_refl) as Sep.
 pose proof (PipelineStatusWrite.exact _ _ _ _ L E N T Arb K A C Width) as Status.
 fold st old i x in Me,Mi,Vec,Mep,Sep,Status.
 split.
 - intros (B&_&V&M&S&J). split;[intro H;exact (proj1 (Me H) (B H))|].
   split;[intro H;exact (proj1 (Vec H) (V H))|].
   split;[intro H;exact (proj1 (Status H) (J H))|].
   destruct (Z.eq_dec (bitSlice x 20 32) 0x341) as [H|H].
   + rewrite H. exact (proj1 (Mep H) (M H)).
   + destruct (Z.eq_dec (bitSlice x 20 32) 0x141) as [G|G].
     * rewrite G. exact (proj1 (Sep G) (S G)).
     * unfold PipelineZicsrEpc.matches. tauto.
 - intros (B&V&J&Q). split;[intro H;exact (proj2 (Me H) (B H))|].
   split;[exact Mi|]. split;[intro H;exact (proj2 (Vec H) (V H))|].
   split;[intro H;rewrite H in Q;exact (proj2 (Mep H) Q)|].
   split;[intro H;rewrite H in Q;exact (proj2 (Sep H) Q)|].
   intro H. exact (proj2 (Status H) (J H)).
Qed.
Theorem bank:operation -> CsrIrq.arbitration old st ->
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> injection).
Proof.
 intros (E&T&K&Rest) Arb.
 pose proof (Rest (proj1 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Arb)) as A.
 unfold injection. destruct (CsrPathRequest.write x) eqn:C.
   - destruct (wide st x) eqn:Wide.
     { unfold wide in Wide. apply andb_true_iff in Wide as [Wide _]. apply Z.eqb_eq in Wide.
       exact (PipelineZicsrReadOnly.groups _ _ _ _ L E N T Arb K A _ _ _ _ _
         (PipelineZicsrWideBank.all _ _ _ _ L E N T Arb K A C Wide)
         (PipelineZicsrWideTrap.all _ _ _ _ L E N T Arb K A C Wide)
         (PipelineWideMasks.status _ _ _ _ L E N T Arb K A C Wide)
         (PipelineWideMasks.enable _ _ _ _ L E N T Arb K A C Wide)
         (PipelineWideMasks.pending _ _ _ _ L E N T Arb K A C Wide)). }
     assert (D:CsrNormalImmediate.command x<>1 -> CsrNormalReadResult.rv32 st).
     { unfold wide in Wide. intro F. rewrite (proj2 (Z.eqb_neq _ _) F),andb_true_r in Wide.
       exact (proj1 (Z.eqb_neq _ _) Wide). }
     destruct (pending x) eqn:J.
     + unfold pending in J. rewrite orb_true_iff,!Z.eqb_eq in J.
       exact (PipelineZicsrPending.all _ _ _ _ L E N T Arb K A C D J).
     + assert (R:CsrPathAccess.ro (bitSlice x 20 32)=false).
       { destruct (proj1 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Arb) as (_&_&Permit).
         change (PipelineZicsrPermit.access old x) in Permit.
         unfold PipelineZicsrPermit.access,CsrPathPermit.deny in Permit. cbv zeta in Permit.
         rewrite C,andb_true_r,!orb_false_iff in Permit. tauto. }
       destruct (classify _ A J R) as [F|F].
       * refine (iff_trans (PipelineZicsrGrant.all _ _ _ _ L E N T Arb K A C D F) _).
         apply and_iff_compat_l. apply and_iff_compat_r. exact (fields E T Arb K A C D).
       * refine (iff_trans (PipelineZicsrEnable.all _ _ _ _ L E N T Arb K A C D F) _).
         assert (Valid:masks old st (bitSlice x 20 32)) by (apply inactive;intuition congruence).
         unfold PipelineZicsrSide.kept. intuition congruence.
   - exact (PipelineZicsrReadOnly.all _ _ _ _ L E N T Arb K A C). 
Qed.
Theorem controls:operation -> CsrIrq.arbitration old st ->
 forall n,(17<=n<=26 \/ 62<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
 intros (E&T&K&Rest) Arb n R.
 pose proof (Rest (proj1 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Arb)) as A.
 destruct (lt_dec n 24);[exact (PipelineZicsrPorts.passes _ _ _ _ L E N T Arb K n ltac:(lia))|].
 destruct (Nat.eq_dec n 24) as [->|B];[exact (PipelineZicsrNext.next _ _ _ _ L E N T Arb K A)|].
 destruct (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) Arb) as [P Q].
 destruct (Nat.eq_dec n 25) as [->|C];[exact P|].
 destruct (Nat.eq_dec n 26) as [->|D];[exact Q|].
 destruct (le_dec 67 n).
 - exact (PipelineZicsrAddress.address _ _ _ _ L E N T Arb K A n ltac:(lia)).
 - exact (PipelineWidth.sources _ _ _ _ L N n ltac:(lia)).
Qed.
Definition ports:=forall n,(17<=n<=70)%nat -> PhysicalEvent.passes st n.
Definition effects:=PipelineZicsrPermit.normal env s j /\ injection /\ PipelineZicsrReturn.returned env s j.
Theorem exact:operation -> (ports <-> effects).
Proof.
 intro O. pose proof O as (E&T&K&Rest).
 pose proof (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) as Permit.
 split.
 - intro P. pose proof (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
     (conj (P 25%nat ltac:(lia)) (P 26%nat ltac:(lia)))) as A.
   pose proof (proj1 Permit A) as U.
   split;[exact U|]. split.
   + apply (proj1 (bank O A)). intros n R;apply P;lia.
   + apply (proj1 (PipelineZicsrReturn.registers _ _ _ _ L E N T A K (Rest U))).
     intros n R;apply P;lia.
 - intros (U&B&G) n R. pose proof (proj2 Permit U) as A.
   destruct (le_dec 67 n);[exact (proj2 (PipelineZicsrReturn.registers _ _ _ _ L E N T A K (Rest U)) G n ltac:(lia))|].
   destruct (le_dec 26 n);[destruct (le_dec n 61)|].
   + exact (proj2 (bank O A) B n ltac:(lia)).
   + exact (controls O A n ltac:(lia)).
   + exact (controls O A n ltac:(lia)).
Qed.
Theorem checker:operation -> (PhysicalChecker.checked st <-> agreement).
Proof.
 intro O. pose proof O as (E&T&K&Rest).
 split.
 - intro Y. assert (P:ports) by (intros n R;exact (PipelineStable.checker_port _ n Y ltac:(lia))).
   destruct (proj1 (exact O) P) as (U&B&G).
   exact (conj U (conj B (conj G (PipelineZicsrFetch.necessary _ _ _ _ L E N T
      (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) U) K Y)))).
 - intros (U&B&G&W). pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) U) as R.
   apply (PhysicalChecker.assemble _ _ _ _ L). intros _.
   refine (conj (proj1 (PipelineWidth.instruction _ _ _ _ L N E))
     (conj (proj2 (PipelineZicsrFetch.exact _ _ _ _ L E N T R K) W)
       (conj (PipelineZicsrTop.fence _ _ _ _ L E N K) _))).
   intros n H. exact (proj2 (exact O) (conj U (conj B G)) n ltac:(lia)).
Qed.
Corollary known:operation -> PipelineZicsrFetch.matches old i -> PipelineZicsrRegisters.ready env s j i x ->
 (PhysicalChecker.checked st <-> PipelineZicsrPermit.normal env s j /\ injection).
Proof.
 intros Q W G. rewrite (checker Q). unfold agreement. split;[tauto|].
 intros [R V]. split;[exact R|]. split;[exact V|]. split;[|exact W].
 destruct Q as (E&T&K&Rest). pose proof (Rest R) as A.
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) R) as Arb.
 exact (proj1 (PipelineZicsrReturn.registers _ _ _ _ L E N T Arb K A)
   (PipelineZicsrRegisters.registers _ _ _ _ L E N T Arb K A G)).
Qed.
Theorem denied: Priority.event (env j) (env(S j)) old i -> LdEnable.trap old=false ->
 CsrPathRequest.candidate x=true -> ~PipelineZicsrPermit.normal env s j ->
 operation /\ ~PhysicalChecker.checked st.
Proof.
 intros E T K D. assert (Q:operation) by (unfold operation;fold old i x;tauto).
 split;[exact Q|]. intro Y. exact (D (proj1 (proj1 (checker Q) Y))).
Qed.
Theorem hart_write: Priority.event (env j) (env(S j)) old i -> LdEnable.trap old=false ->
 CsrPathRequest.candidate x=true -> bitSlice x 20 32=0xf14 -> CsrPathRequest.write x=true ->
 operation /\ ~PhysicalChecker.checked st.
Proof.
 intros E T K H W. apply (denied E T K). intros (_&_&P).
 change (PipelineZicsrPermit.access old x) in P.
 unfold PipelineZicsrPermit.access,CsrPathPermit.deny in P. cbv zeta in P.
 rewrite H,W in P. change (CsrPathAccess.ro 0xf14) with true in P.
 rewrite andb_true_r,orb_true_r in P. discriminate.
Qed.
End Step.
End PipelineZicsrRetire.

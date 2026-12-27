From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutRobFlags.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapCases.
From Huma Require Import HumaDutTrapAgreement HumaDutTrapNextReplay HumaDutTrapNextAdmits
 HumaDutIrqAllow HumaDutModeNextTrap HumaDutModeNextPort HumaDutModeRef HumaDutIrqVector
 HumaDutPriority HumaDutCsrEvent HumaDutFenceNextDenied HumaDutFenceNextFetch HumaDutFetchLine
 HumaDutCsrPathExact HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineNormal
 HumaDutPipelineNormalWalk HumaDutPipelineWalk HumaDutOrdinaryEntry HumaDutChecker
 HumaDutStqFastTypeQNoA HumaDutGprOrigin HumaDutGprOriginMatch.
Module KnownMismatch.
(* Restrict each comparison independently. Keep failure directions available. *)
Definition seip env (s:nat->IFF) j i :=
 RobSpan.count (fst(s j))=S i /\ flag (env j) 6=true /\
 flag (env j) 5<>CsrPathCommand.previous env s j.
Definition machine old :=
 ModeNextTrap.bypass (word old 89888)=true /\
 TrapCases.fired (word old 235492) (ModeNextTrap.cause old)=true.
Definition denied old st i :=
 CsrIrq.taken old=false /\ LoadDecode.accepted st=true /\
 FenceFetch.sf_key (FetchLine.instruction old i)=0x12000073 /\
 FenceFetch.permitted (TrapLogic.mode old) (word old 235490)=false /\
 RobFlags.kind old i=12 /\ RobFlags.exceptions old i=false.
Definition trap (env:nat->State) s j :=
 DutTrace.signal (env j) reset_n_id 1 1 /\ TrapNextReplay.failure s j=true.
Lemma seip_iff env s j i : CsrPathExact.required env s j i <-> ~seip env s j i.
Proof.
 split.
 - intros R (Last&En&Diff). exact (Diff (R Last En)).
 - intros H Last En. destruct (Bool.bool_dec (flag (env j) 5) (CsrPathCommand.previous env s j)) as [A|A].
   + exact A.
   + exfalso. exact (H (conj Last (conj En A))).
Qed.
Lemma diagnostic init env s j : DutTrace.legal init env s j ->
 (DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0)) <-> ~trap env s j).
Proof.
 intro L. rewrite (TrapNextReplay.diagnostic _ _ _ _ L). split.
 - intros F [R H]. rewrite (F R) in H. discriminate.
 - intros H R. apply not_true_iff_false. intro B. exact (H (conj R B)).
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma machine_iff : PhysicalGuard.active st -> CsrIrq.arbitration old st ->
 CsrIrq.taken old=false -> CsrIrq.synchronous old=true -> TrapAgreement.mismatch old=false ->
 TrapLogic.mode old=3 -> (PhysicalEvent.passes st 27 <-> ~machine old).
Proof.
 intros A B I S0 D M. unfold st. rewrite (ModeNextPort.synchronous _ _ _ _ L A B I S0 D).
 unfold ModeNextTrap.aligned,machine. fold old. rewrite M. cbn [Z.ltb Z.compare].
 split.
 - intros F [P Q]. specialize (F P). congruence.
 - intros H P. apply not_true_iff_false. intro Q. exact (H (conj P Q)).
Qed.
Lemma fence : denied old st i -> ~CsrIrq.arbitration old st.
Proof.
 intros (T&A&K&D&X&P).
 exact (proj2 (proj2 (FenceDenied.mismatch _ _ _ _ L E T A K D X P))).
Qed.
Definition stray := ~TrapNextAdmits.routing s j.
Definition tie := ~TrapNextAdmits.no_tie old.
Lemma irq_presence : CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) <->
 (IrqAllow.gs old=true \/ TrapNextAdmits.routing s j).
Proof. exact (TrapNextAdmits.presence_iff _ _ _ _ i L E). Qed.
Lemma irq_code : CsrIrq.taken old=true ->
 ((flag old 56995=negb (ModeRef.delegate st) /\ IrqVector.code old=CsrIrq.cause st) <->
 TrapNextAdmits.routing s j /\ TrapNextAdmits.no_tie old).
Proof. exact (TrapNextAdmits.code_iff _ _ _ _ i L E). Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis D:PipelineNormal.request env s j i x.
Theorem ordinary n : (n<=70)%nat ->
 ((2<=n<=11)%nat -> PipelineWalk.request env s j i x) ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> ~seip env s j i)).
Proof.
 intros B W. unfold st. rewrite (PipelineNormalWalk.port _ _ _ _ L E N C D n B W).
 unfold PipelineNormalWalk.needed. rewrite <-seip_iff. reflexivity.
Qed.
Theorem bare : PipelineWalk.bare old -> (PhysicalChecker.checked st <-> ~seip env s j i).
Proof.
 intro B. rewrite <-seip_iff. exact (PipelineNormalWalk.bare _ _ _ _ L E N C D B).
Qed.
End Step.
End KnownMismatch.

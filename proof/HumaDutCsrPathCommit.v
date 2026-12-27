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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathMachine HumaDutCsrPathSupervisor.
Import CsrPathWrite CsrNormalInject CsrNormalAligned CsrNormalBitMatch CsrNormalPort.
From Huma Require Import HumaDutCsrPathTail HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
 HumaDutCsrNormalReadResult HumaDutCsrNormalSkip HumaDutArbBus HumaDutReclaim HumaStoreChecker
 HumaDutCsrPathBits HumaDutCsrPathZicsr HumaDutCsrNormalMisaPolicy HumaDutChecker.

Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathView.
Import CsrPathBits CsrPathZicsr CsrNormalReadResult.

From Huma Require Import HumaDutCsrPathReads HumaDutCsrPathTerminal
 HumaDutPriority HumaDutStoreRetirement HumaDutRobDoneSpan HumaDutCsrNormalMisaLink HumaDutCsrNormalFinal HumaDutTrapNextSeip.
Import CsrPathTerminal CsrNormalMasks CsrPathCommand.
Module CsrPathCommit.
(* A nonterminal lane compares against the pre-edge CSR. The terminal lane
   accounts for the current software write before sampling the external pin. *)
Definition software env s k :=
 if accepts s k 0x344 then apply_bit (command (CsrNormalHistory.packet s k)) (previous env s k)
 else previous env s k.
Definition required (env:nat->State) (s:nat->IFF) k i :=
 RobSpan.count (fst (s k))=S i -> flag (env k) 6=true -> flag (env k) 5=software env s k.
Definition aligned s k old st i :=
  enabled st 0x344 = (terminal st i && machine old) /\
  enabled st 0x144 = (terminal st i && supervisor old) /\
  (enabled st 0x344 || enabled st 0x144=true ->
    CsrNormalOrigin.correspondence s k old st i /\ (mode st<>1 -> rv32 st)).
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Let A:=StoreRetirement.active _ _ _ _ L E.
Lemma positive : k<>O.
Proof.
 clear A. intro Y. subst k. pose proof (proj1 (proj2 E)) as R.
 destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
 discriminate (Retire.unique _ _ _ _ _ R Z).
Qed.
Lemma soft : software env s k = if machine old then Z.testbit (CsrNormalPort.result old) 9
 else Z.testbit (word old 235487) 9.
Proof.
 unfold software. pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite <- (address _ _ _ _ _ P positive). fold old. fold (machine old).
 assert (Y:Z.testbit (word old 235487) 9=previous env s k).
 { pose proof positive as N. destruct k;[contradiction|exact (history _ _ _ _ P)]. }
 rewrite <-Y. destruct (machine old) eqn:W;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 symmetry. refine (CsrPathCommand.result d old _ H _ W).
 destruct (CsrNormalHistory.trace _ _ _ _ _ L A W) as (_&_&I&U&V).
 split;[exact U|]. split;[exact V|]. rewrite I. apply andb_true_iff in W as [_ W].
 apply Z.eqb_eq in W. exact W.
Qed.
Lemma passive : machine old=false -> (required env s k i <-> CsrPathTerminal.required env s k i).
Proof.
 intro W. unfold required,CsrPathTerminal.required. rewrite soft,W.
 pose proof (previous_iff _ _ _ _ L E) as Y. fold old in Y. rewrite <-Y. reflexivity.
Qed.
Lemma quiet : enabled st 0x344=false -> enabled st 0x144=false ->
 (terminal st i=true -> machine old=false /\ supervisor old=false) ->
 (check37 (env k) old st i <-> required env s k i).
Proof.
 intros U V D. unfold required. fold old.
 pose proof (terminal_iff _ _ _ _ L E) as T. fold old st i in T. rewrite <-T,soft.
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as X. fold old st in X.
 split.
 - intro J. pose proof (resolve37 _ _ _ _ X J) as B.
   unfold expect37,value37 in B. rewrite U,V,X in B.
   intro R. destruct (D R) as [P Q]. rewrite P. rewrite R in B.
   unfold CsrNormalInject.mip,CsrNormalInject.raw in B.
   change (CsrNormalInject.writes old 0x344 0x144) with (machine old || supervisor old) in B.
   rewrite P,Q in B. cbn [orb] in B.
   intros F. apply (f_equal (fun x=> Z.testbit x 9)) in B. cbn beta in B.
   rewrite TrapNextSeip.bit9,F,Z.land_spec in B. rewrite B. apply andb_true_r.
 - intros J _. unfold expect37,value37. rewrite U,V,X.
   destruct (terminal st i) eqn:R;[|reflexivity].
   destruct (D eq_refl) as [P Q]. rewrite P in J.
   apply unchanged.
   + change (machine old || supervisor old=false). now rewrite P,Q.
   + apply CsrPathTerminal.unchanged. exact (J eq_refl).
Qed.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old=false -> PhysicalChecker.matching old st i.
Hypothesis B:aligned s k old st i.
Theorem bridge : check37 (env k) old st i <-> required env s k i.
Proof.
 destruct B as (U&V&G).
 destruct (enabled st 0x344) eqn:X.
 - destruct (G eq_refl) as [G0 R].
   symmetry in U. apply andb_true_iff in U as [T W].
   pose proof (CsrPathReads.mip _ _ _ _ L A C M G0 T R W X) as Z0. fold st old i in Z0.
   rewrite Z0. unfold required. rewrite soft,W. fold old.
   pose proof (proj1 (terminal_iff _ _ _ _ L E) T) as N. fold old i in N. tauto.
 - destruct (enabled st 0x144) eqn:Y.
   + destruct (G eq_refl) as [G0 R].
     symmetry in V. apply andb_true_iff in V as [T W].
     rewrite T in U. change (false=machine old) in U.
     pose proof (CsrPathReads.sip _ _ _ _ L A C M G0 T R W Y) as Z0. fold st old i in Z0.
     rewrite Z0. unfold required. rewrite soft,<-U. fold old. unfold Seip.stable.
     pose proof (proj1 (terminal_iff _ _ _ _ L E) T) as N. fold old i in N. tauto.
   + apply (quiet X Y). intro T. rewrite T in U,V. split;[exact (eq_sym U)|exact (eq_sym V)].
Qed.
Theorem masks :
 (PhysicalEvent.passes st 37 <-> required env s k i) /\
 (PhysicalEvent.passes st 51 <-> required env s k i).
Proof. rewrite <-bridge. exact (CsrPathZicsr.aliases _ _ _ _ L A). Qed.
Theorem bank f :
 CsrNormalMisaLink.requirement s k (env k) old st i 37 f <-> required env s k i.
Proof.
 rewrite <-bridge. unfold CsrNormalMisaLink.requirement.
 destruct (LdEnable.trap old);reflexivity.
Qed.
End Trace.
End CsrPathCommit.

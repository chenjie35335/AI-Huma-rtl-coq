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
Module CsrPathCommand.
Import StatusBits CsrPathWrite CsrPathInject CsrNormalBuffer CsrNormalHistory.
Local Open Scope Z_scope.
(* The source of a software update is the last accepted CSR packet, and
   the target is selected at ROB commit, even if the observed slot differs. *)
Definition accepts (s:nat->IFF) j a :=
 let st:=fst (s j) in Grant.access st && valid st && (idx (packet s j) =? a).
Lemma address start env s j a : DutTrace.legal start env s j -> (j<>O)%nat ->
 CsrReadonly.write (fst (s j)) a = accepts s j a.
Proof.
 intros L N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold accepts,CsrReadonly.write. rewrite (BankRead.grant_value _ _ H),(Grant.grant _ _ H).
 fold (CsrNormalBuffer.valid (fst (s j))). destruct (CsrNormalBuffer.valid (fst (s j))) eqn:V.
 - destruct (past _ _ _ _ L N V) as (_ & _ & _ & _ & A). now rewrite A.
 - now rewrite andb_false_r.
Qed.
Definition command ex :=
 let x:=Z.testbit (src ex) 9 in
 if op ex =? 2 then (if x then Some true else None)
 else if op ex =? 3 then (if x then Some false else None)
 else Some x.
Definition apply_bit (u:option bool) prev := match u with Some b=>b|None=>prev end.
Lemma result d st ex : observed d st -> payload ex st ->
 machine st=true ->
 Z.testbit (CsrNormalPort.result st) 9 =
 apply_bit (command ex) (Z.testbit (word st 235487) 9).
Proof.
 intros H (M & S & _) W.
 unfold machine,CsrReadonly.write in W. apply andb_true_iff in W as [_ W]. apply Z.eqb_eq in W.
 assert (Q:CsrNormalPort.read_csr st=word st 235487).
 { rewrite (CsrNormalReadDut.bus _ _ H),W. cbn [Z.eqb]. now rewrite !Z.lor_0_l,!Z.lor_0_r. }
 unfold CsrNormalPort.result,command. rewrite M,S,Q.
 destruct (op ex =? 2);[rewrite Z.lor_spec|destruct (op ex =? 3);[rewrite Z.land_spec,inv_bit by lia|]].
 all: destruct (Z.testbit (src ex) 9);reflexivity.
Qed.
Definition event (env:nat->State) (s:nat->IFF) j :=
 let pins:=env j in
 if flag pins 2 then
   if flag pins 6 then Some (flag pins 5)
   else if accepts s j 0x344 then command (packet s j) else None
 else Some false.
Lemma override_bit pins x :
 Z.testbit (inject pins x) 9=override pins x 6 5 9.
Proof.
 unfold inject,layout.
 destruct (override pins x 6 5 9);status_bit.
Qed.
Lemma selected pins st x :
 Z.testbit (drive pins st x) 9 =
 if flag pins 6 then flag pins 5
 else if machine st then Z.testbit (CsrNormalPort.result st) 9 else Z.testbit x 9.
Proof.
 unfold drive. destruct (on_edge pins st) eqn:D.
 - rewrite override_bit. unfold override. rewrite seip. reflexivity.
 - unfold on_edge in D. rewrite !orb_false_iff in D. destruct D as [[[[M _] _] E] _].
   now rewrite M,E.
Qed.
Theorem step start env s j : DutTrace.legal start env s (S j) ->
 Z.testbit (word (fst (s (S j))) 235487) 9 =
 apply_bit (event env s j) (Z.testbit (word (fst (s j)) 235487) 9).
Proof.
 intro L. rewrite (CsrPathStep.step _ _ _ _ L).
 pose proof (DutEdge.previous _ _ _ _ L) as Q.
 unfold CsrPathStep.advance,event. destruct (flag (env j) 2) eqn:R;[|reflexivity].
 assert (N:j<>O) by (intro F;subst j;rewrite (CsrPathStep.first _ _ _ Q) in R;discriminate).
 rewrite selected. destruct (flag (env j) 6);[reflexivity|].
 rewrite <- (address _ _ _ _ _ Q N). fold (machine (fst (s j))).
 destruct (machine (fst (s j))) eqn:M;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ Q) as [d H].
 refine (result _ _ _ H _ M).
 pose proof M as W. unfold machine,CsrReadonly.write in W.
 rewrite (BankRead.grant_value _ _ H),!andb_true_iff in W.
 exact (proj2 (proj2 (past _ _ _ _ Q N (proj2 (proj1 W))))).
Qed.
Fixpoint newest (n:nat) := match n with O=>[]|S k=>k::newest k end.
Definition previous env s j := latest (event env s) (fun b=>b) false (newest j).
Theorem history start env s j : DutTrace.legal start env s (S j) ->
 Z.testbit (word (fst (s (S j))) 235487) 9 = previous env s (S j).
Proof.
 induction j as [|j IH];intro L;rewrite (step _ _ _ _ L);unfold previous;cbn [newest latest].
 - unfold event. rewrite (CsrPathStep.first _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
 - rewrite (IH (DutEdge.previous _ _ _ _ L)). destruct (event env s (S j));reflexivity.
Qed.
End CsrPathCommand.

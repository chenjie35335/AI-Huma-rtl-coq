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
Module CsrPathStep.
Import CsrPathWrite CsrPathInject.
Local Open Scope Z_scope.
Definition advance pins st x :=
 if flag pins 2 then drive pins st x else 0.
Fixpoint replay (env:nat->State) (s:nat->IFF) (j:nat) :=
 match j with O=>0 | S k=>advance (env k) (fst (s k)) (replay env s k) end.
Theorem step start env s j :
 DutTrace.legal start env s (S j) ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 word after 235487=advance (env j) st (word st 235487).
Proof.
 intros L st after.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 pose proof (DutEdge.previous _ _ _ _ L) as Q.
 destruct (DutInput.at_edge _ _ _ _ Q) as [d [H [I D]]].
 assert (T:row_at inputs 7 1267=Some (RV.Eqn 379613 32 false None (RV.resize 32 (RV.lit 1 0))))
   by (vm_compute;reflexivity).
 destruct (D _ _ _ T) as [v [Y V]].
 assert (A:good d st 32 (node 379613) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
 pose proof (Seip.input_bit d st (env j) 2 1 ltac:(vm_compute;reflexivity) I D) as R.
 pose proof (LoadLogic.mux d st H 323657 343 20 32 57358 CsrPathInject.row (node 235487) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia)
   (CsrPathInject.gated d st (env j) H I D) (CsrPathInject.placed d st (env j) H I D)
   (PhysicalPc.get d st H 235487 32 848 846 ltac:(vm_compute;auto))) as J.
 pose proof (LoadLogic.mux d st H 323658 346 72 32 2 (node 323657) (node 379613) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R J A) as B.
 assert (O:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
 pose proof (LoadLogic.mux d st H 323659 348 246 32 2 (node 323658) (RV.lit 32 0) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R B O) as F.
 pose proof (EdgeRetire.capture p st after 235487 32 323659 848 846 348 246 P U
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
 assert (N:word after 235487=word st 323659) by (unfold word;now rewrite C).
 pose proof (CsrPathWrite.programmed _ _ _ _ Q) as M. fold st in M.
 rewrite N,(CsrWrite.same d st _ _ F),(CsrNormalInject.raw37 d st H),M.
 unfold advance,drive. destruct (flag (env j) 2);reflexivity.
Qed.
Lemma first start env s : DutTrace.legal start env s O -> flag (env O) 2=false.
Proof.
 intros (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ R] & _).
 change (sfind 2 (env O)=value 1 0) in R.
 unfold flag,word. rewrite R. reflexivity.
Qed.
Theorem history start env s j :
 DutTrace.legal start env s (S j) ->
 word (fst (s (S j))) 235487=replay env s (S j).
Proof.
 induction j as [|j IH];intro L;rewrite (step _ _ _ _ L).
 - cbn [replay]. unfold advance. rewrite (first _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
 - rewrite (IH (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
End CsrPathStep.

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
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
  HumaDutCsrNormalRead HumaDutCsrNormalSkip HumaDutCsrNormalData HumaStoreChecker
  HumaDutCsrNormalReadResult.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathHeld HumaDutCsrPathReadPort HumaDutCsrNormalReadView
 HumaDutCsrReadonly HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalRequest
 HumaDutRdLookup HumaDutRdPlan HumaDutRdDecode HumaDutUpper HumaDutNoWrite HumaDutUValue
 HumaDutGprAddr HumaDutResult HumaDutResultPath HumaDutCsrPathRequest HumaDutCsrNormalImmediate.
From Huma Require Import HumaDutCsrPathLookup HumaDutCsrPathPermit.
From Huma Require Import HumaDutCsrPathTrapHeld HumaDutCsrNormalPins.
From Huma Require Import HumaDutCsrPathMachineTail HumaDutCsrPathMachineHeld HumaDutCsrPathView.
From Huma Require Import HumaDutCsrPathAliasPending HumaDutCsrPathAliasWindow HumaDutCsrPathMachine HumaDutCsrPathTail HumaDutIrqPack HumaDutIrqCapture HumaDutIrqEnabled HumaDutArbBus.
From Huma Require Import HumaDutCsrPathAliasRead HumaDutCsrPathMachineValue HumaDutStatusShadow.
From Huma Require Import HumaDutMatchDecodeBus HumaDutSeip HumaDutInput HumaDutRetire HumaDutGrant HumaDutBankRead.
Module CsrPathHart.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult.
Lemma step init env s j :
 DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 flag (fst(s j)) 89879=false ->
 word (fst(s(S j))) 235482=word (fst(s j)) 235482.
Proof.
 intros L P N.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [J U]].
 pose proof (DutEdge.previous _ _ _ _ L) as T.
 destruct (DutInput.at_edge _ _ _ _ T) as [d [H [I B]]].
 set (old:=fst(s j)) in *.
 assert (R:PhysicalGuard.read d old 2 true).
 { pose proof (Seip.input_bit d old (env j) 2 1 Retire.reset_row I B) as V.
   unfold MatchDecodeBus.powered in P. now rewrite P in V. }
 assert (No:flag old 57254=false).
 { rewrite (BankRead.grant_value _ _ H),(Grant.grant _ _ H).
   unfold Grant.access. rewrite N,andb_false_r. reflexivity. }
 assert (D:forall k w eq, row_at inputs 7 eq=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
 exists x, good d old w (node k) x).
 { intros k w i X. destruct (B _ _ _ X) as [x [A Z]]. exists x. exact (conj A (eq_trans (I _ _ _ X) Z)). }

 pose proof (CsrNormalInject.gate d old H 57300 248 57299 951 3860
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (CsrPathHeld.drive _ _ _ _ H J U R D 235482 57300 57449 323420 323417 323418 323419 379534 841 309 58 173 456 18 176 1188
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
Qed.
Lemma physical d st : observed d st -> word st 53425=3860 ->
 word st 57202=word st 235482.
Proof.
 intros H E. pose proof (CsrPathReadPort.bus _ _ H) as X. rewrite E in X.
 cbn [Z.eqb Pos.eqb] in X;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;exact X.
Qed.
Lemma sample init env s k :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let st:=fst(s(S k)) in
 rv32 st -> word st 216475=3860 ->
 bitSlice (word st 74574) 0 32=word old 235482.
Proof.
 intros L old st W X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 pose proof (PhysicalPc.get _ _ J 235482 32 848 841 ltac:(vm_compute;auto)) as Q.
 pose proof (CsrReadonly.sample _ _ J _ 232771 32 235482 846 805 848 841 _ T
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as Sample. fold old st in Sample.
 pose proof (proj1 (CsrPathPermit.gates _ _ H)) as Gate. rewrite X in Gate.
 apply (CsrPathAliasRead.choose _ _ H);[exact (proj1 Q)|].
 rewrite X. change (CsrNormalData.prior st=word old 235482).
 assert (K:CsrPathMachineTail.machine (word st 216475)) by
  (rewrite X;unfold CsrPathMachineTail.machine;cbn [In];tauto).
 destruct (CsrPathMachineTail.route _ _ H K) as [A B]. rewrite X in A,B.
 change (raw st=word st 232771) in A. rewrite Sample in A.
 rewrite (CsrPathAliasRead.actual _ _ H _ _ _ W Gate X eq_refl A B).
 change (Z.land (word old 235482) (Z.ones 32)=word old 235482).
 rewrite Z.land_ones by lia. exact (Z.mod_small _ _ (proj1 Q)).
Qed.
End CsrPathHart.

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
From Huma Require Import HumaDutCsrPathAliasRead.
Module PipelineZicsrBypass.
Import CsrNormalReadHead CsrNormalReadResult IrqPack CsrPathAliasRead.
Lemma alias x y : Z.land (Z.land x 0x222) y=Z.land x (Z.land y 0x222).
Proof. now rewrite <- Z.land_assoc,(Z.land_comm 0x222 y). Qed.
Lemma bound x y : 0<=Z.land (Z.land x 0x222) y<2^32.
Proof. rewrite <-Z.land_assoc,(Z.land_comm 0x222 y),Z.land_assoc.
 exact (IrqSample.bound (Z.land x y) 0x222 32 ltac:(lia) eq_refl). Qed.
From Huma Require Import HumaDutCsrPathReadFamily HumaDutCsrNormalMisaValue.
Definition pending (f:CsrPathReadFamily.row):=
 match f with CsrPathReadFamily.Changing SIP | CsrPathReadFamily.Changing MIP=>true | _=>false end.
Theorem sample init env s k f :
 DutTrace.legal init env s (S k) -> k<>O ->
 let old:=fst(s k) in let st:=fst(s(S k)) in
 f<>SIE -> word st 216475=address f ->
 bitSlice (word st 74574) 0 32=value_at old f.
Proof.
 intros L NZ old st W X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (IrqSample.captured _ _ _ _ L) as (P&Q&E&D). fold old st in P,Q,E,D.
 pose proof (CsrPathAliasPending.canonical _ _ _ _ (DutEdge.previous _ _ _ _ L) NZ) as C. fold old in C.
 assert (G:good d st 32 (node 208552) (word old 235487)).
 { pose proof (soft_value d st H 232774 846 808 32 ltac:(vm_compute;auto) (or_intror eq_refl)) as U.
   pose proof (lines_value d st H) as V. rewrite P in U. rewrite Q in V.
   pose proof (IrqSample.union d st H (word old 235487) (soft 32 232774 846 808) lines ltac:(vm_compute;reflexivity) U V) as M.
   rewrite C in M. split;[rewrite <-C;apply IrqSample.bound;[lia|reflexivity]|exact M]. }
 pose proof (proj2 (CsrNormalReadHead.head _ _ H)) as Mask.
 assert (Del:ArbBus.val st delegation=Z.land (word old 235491) 0x222).
 { rewrite CsrPathView.delegated,D. reflexivity. }
 pose proof (proj1 (CsrPathPermit.gates _ _ H)) as Gate. rewrite X in Gate.
 apply (choose _ _ H).
 { destruct f;[apply bound|apply bound|exact (proj1 G)]. }
 rewrite X. destruct f.
 - contradiction.
 - change (word st 216475=324) in X.
   assert (V:mask st=Z.land (word old 235491) 0x222) by (unfold mask;rewrite X;exact Del).
   rewrite V in Mask. change (good d st 64 (node 74542) (Z.land (Z.land (word old 235487) 0x222) (word old 235491))).
   rewrite alias. exact (masked _ _ H _ _ (IrqSample.bound (word old 235491) 0x222 32 ltac:(lia) eq_refl) G Mask).
 - change (word st 216475=836) in X.
   assert (V:mask st=0xaaa) by (unfold mask;rewrite X;exact (proj2 (CsrPathTail.tail _ _ H X))).
   rewrite V in Mask. pose proof (masked _ _ H _ 0xaaa ltac:(lia) G Mask) as A.
   rewrite C in A. exact A.
Qed.
Lemma bypass init env s j f :
 DutTrace.legal init env s (S j) -> j<>O ->
 let old:=fst(s j) in let st:=fst(s(S j)) in
 pending f=true -> word st 216475=CsrPathReadFamily.address f ->
 bitSlice (word st 74574) 0 32=CsrPathReadFamily.value_at old f.
Proof.
 intros L B old st P A. destruct f as [c|[]| | ];try discriminate.
 - exact (sample _ _ _ _ SIP L B ltac:(discriminate) A).
 - exact (sample _ _ _ _ MIP L B ltac:(discriminate) A).
Qed.
Lemma ordinary d st f : observed d st -> pending f=false -> word st 216475=CsrPathReadFamily.address f ->
 bitSlice (word st 74574) 0 32=CsrNormalData.prior st.
Proof.
 intros H P A. apply (choose d st H _ (proj1 (CsrNormalData.source _ _ H))).
 rewrite A. destruct f as [[[| | | | | |[]]|[]]|[]| | ];try discriminate;reflexivity.
Qed.
Theorem mxl2 init env s j f :
 DutTrace.legal init env s (S j) -> j<>O ->
 let old:=fst(s j) in let st:=fst(s(S j)) in
 bitSlice (word st 232775) 30 32=2 -> word st 216475=CsrPathReadFamily.address f ->
 bitSlice (word st 74574) 0 32=(if pending f then CsrPathReadFamily.value_at old f else 0).
Proof.
 intros L B old st W A. destruct (pending f) eqn:P;[exact (bypass _ _ _ _ _ L B P A)|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (eq_trans (ordinary d st f H P A) (CsrNormalMisaValue.inactive d st H W)).
Qed.
End PipelineZicsrBypass.

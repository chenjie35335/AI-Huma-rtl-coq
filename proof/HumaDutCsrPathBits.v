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
Module CsrPathBits.
Definition triple a b c := parts (parts 0 (IrqBits.grp (Z.b2z c)) 22 4)
  (parts (IrqBits.grp (Z.b2z b)) (parts (Z.b2z a) 0 1 1) 4 2) 26 6.
Lemma unique a b c x y z :
 triple a b c=triple x y z <-> a=x /\ b=y /\ c=z.
Proof.
 split.
 - intro E. pose proof (f_equal (fun t=> Z.testbit t 1) E) as A.
   pose proof (f_equal (fun t=> Z.testbit t 5) E) as B.
   pose proof (f_equal (fun t=> Z.testbit t 9) E) as C.
   assert (T:forall a b c,Z.testbit (triple a b c) 1=a /\ Z.testbit (triple a b c) 5=b /\ Z.testbit (triple a b c) 9=c)
    by (intros [] [] [];repeat split;reflexivity).
   cbn beta in A,B,C. destruct (T a b c) as (P&Q&R). destruct (T x y z) as (U&V&W).
   rewrite P,U in A. rewrite Q,V in B. rewrite R,W in C. auto.
 - intros (->&->&->). reflexivity.
Qed.
Lemma soft x : Z.land x 0x222=triple (Z.testbit x 1) (Z.testbit x 5) (Z.testbit x 9).
Proof. symmetry. exact (IrqBits.smask 32 x (or_intror eq_refl)). Qed.
Lemma alias x y (d:bool) :
 CsrPathSupervisor.merge (Z.land x 0x222) (if d then 2 else 0) y =
 triple (if d then Z.testbit y 1 else Z.testbit x 1) (Z.testbit x 5) (Z.testbit x 9).
Proof.
 unfold CsrPathSupervisor.merge. rewrite <-Z.land_assoc.
 destruct d.
 - change (Z.land 0x222 (inv32 2)) with (Z.lor (2^9) (2^5)).
   change (Z.land y 2) with (Z.land y (2^1)).
   rewrite Z.land_lor_distr_r,!IrqBits.singleton by lia.
   destruct (Z.testbit x 9),(Z.testbit x 5),(Z.testbit y 1);reflexivity.
 - rewrite Z.land_0_r,Z.lor_0_r. apply soft.
Qed.
Definition reads_at old st n :=
 reads (mode st) n (selected st)=true -> Z.testbit (read_csr old) n=Z.testbit (prior st) n.
Definition machine_ok pins old st :=
 reads_at old st 1 /\ reads_at old st 5 /\
 (if flag pins 6 then flag pins 5=Z.testbit (modify st) 9 else reads_at old st 9).
Definition supervisor_ok pins old st :=
 (Z.testbit (word old 235491) 1=true -> reads_at old st 1) /\
 (flag pins 6=true -> flag pins 5=Z.testbit (word old 235487) 9).
Lemma matching old st n : ctrl old=mode st -> operand old=selected st -> 0<=n<32 ->
 (Z.testbit (CsrNormalPort.result old) n = Z.testbit (modify st) n <-> reads_at old st n).
Proof.
 intros C S R. rewrite CsrNormalBitMatch.computed.
 change (CsrNormalPort.result old) with (CsrNormalBitMatch.drive (ctrl old) (operand old) (read_csr old)).
 rewrite C,S. exact (visible _ _ _ _ _ R).
Qed.
Lemma machine_case pins old st :
 ctrl old=mode st -> operand old=selected st -> machine old=true ->
 (packed (pending old (word old 235487)) (if flag pins 6 then flag pins 5 else Z.testbit (pending old (word old 235487)) 9)
 = Z.land (modify st) 0x222 <-> machine_ok pins old st).
Proof.
 intros C S M. unfold pending. rewrite M. cbn [orb].
 unfold packed,IrqBits.piece.
 change (parts (parts 0 (IrqBits.grp (Z.b2z ?c)) 22 4) (parts (IrqBits.grp (Z.b2z ?b)) (parts (Z.b2z ?a) 0 1 1) 4 2) 26 6) with (triple a b c).
 rewrite soft,unique,!put_bit by lia.
 change (Z.testbit (CsrPathWrite.mask old true) 1) with true.
 change (Z.testbit (CsrPathWrite.mask old true) 5) with true.
 change (Z.testbit (CsrPathWrite.mask old true) 9) with true.
 cbn beta iota. unfold machine_ok. destruct (flag pins 6);rewrite !(matching old st _ C S) by lia;reflexivity.
Qed.
Lemma supervisor_case pins old st :
 ctrl old=mode st -> operand old=selected st -> machine old=false -> supervisor old=true ->
 (packed (pending old (word old 235487)) (if flag pins 6 then flag pins 5 else Z.testbit (pending old (word old 235487)) 9)
 = CsrPathSupervisor.merge (Z.land (word old 235487) 0x222) (deleg old) (modify st)
 <-> supervisor_ok pins old st).
Proof.
 intros C S M T. unfold pending. rewrite M,T. cbn [orb].
 unfold packed,IrqBits.piece.
 change (parts (parts 0 (IrqBits.grp (Z.b2z ?c)) 22 4) (parts (IrqBits.grp (Z.b2z ?b)) (parts (Z.b2z ?a) 0 1 1) 4 2) 26 6) with (triple a b c).
 unfold CsrPathWrite.mask,deleg,supervisor_ok. cbn beta iota.
 rewrite alias,unique,!put_bit by lia.
 destruct (Z.testbit (word old 235491) 1), (flag pins 6);
 change (Z.testbit 2 1) with true || idtac;
 try change (Z.testbit 2 5) with false;
 try change (Z.testbit 2 9) with false;
 try change (Z.testbit 0 1) with false;
 try change (Z.testbit 0 5) with false;
 try change (Z.testbit 0 9) with false;
 cbn beta iota; try rewrite (matching old st _ C S) by lia;intuition discriminate.
Qed.
End CsrPathBits.

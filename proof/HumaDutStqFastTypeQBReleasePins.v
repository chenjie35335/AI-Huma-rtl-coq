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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutNpcDeepTagRelay HumaDutNpcDeepRelay HumaDutStqFastTypeQBClear HumaDutCapture HumaDutStqFastTypeQCutTag.
Module StqFastTypeQBReleasePins.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBFire.
Definition code (l:bool):=NpcDeepRelay.key l 236616.
Definition done (l:bool):=if l then 53166 else 53144.
Definition shifted (l:bool):=VExprBinOp VBinShl (RV.lit 32 1)
 (VExprCond (VExprBinOp VBinLt (node (code l)) (RV.lit 32 32)) (node (code l)) (RV.lit 32 32)).
Definition serial_pin (l:bool):=if l then ReadZero.L 236645 849 673 else ReadZero.L 236616 849 644.
Definition direct (l:bool):=if l then ReadZero.L 53531 8 862 else ReadZero.L 53519 8 847.
Definition mark (l:bool):=if l then ReadZero.L 53532 297 818 else ReadZero.L 53520 297 812.
Definition hit (l:bool):=if l then ReadZero.L 53547 302 502 else ReadZero.L 53546 302 490.
Definition select l:=VExprCond (node (done l)) (op (direct l)) (RV.lit 32 0).
Lemma links l : id (serial_pin l)=code l /\ atwidth (serial_pin l) 5 /\
 located 296 (if l then 114 else 113) (done l) 1 /\ drives (direct l) 32 (shifted l) /\
 drives (mark l) 32 (select l) /\ drives (hit l) 32 (both (op (mark l)) (RV.lit 32 (2^32-1))).
Proof. destruct l;vm_compute;repeat constructor. Qed.
Lemma reduced d st l n : 0<=n<32 -> ev d st (node (code l)) = value 5 n ->
 ev d st (RV.resize 32 (shifted l)) = value 32 (2^n).
Proof.
 intros B A. unfold ev,shifted,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
 replace n with (Z.of_nat (Z.to_nat n)) by lia.
 assert (U:(Z.to_nat n<32)%nat) by lia. revert U. generalize (Z.to_nat n). intros k K.
 do 32 (destruct k;[reflexivity|]);lia.
Qed.
Definition finished st l k:=flag st (done l) && (NpcDeepTagRelay.label st l=?k).
Section Pin.
Context {d st} (H:observed d st).
Lemma gate l : models d st 32 (op (hit l)) (finished st l).
Proof.
 destruct (links l) as (I&A&B&C&D&E).
 pose proof (PhysicalPc.get d st H _ _ _ _ A) as [W M]. rewrite I in W,M.
 set (x:=word st (code l)) in *. change (0<=x<32) in W.
 assert (T:models d st 32 (op (direct l)) (fun k=>x=?k)).
 { exists (2^x). split.
   - exact (compute _ _ H _ _ _ _ _ _ C (reduced _ _ _ _ W M)).
   - intros k K. unfold test. destruct (Z.eq_dec x k) as [->|U].
     + rewrite Z.pow2_bits_true,Z.eqb_refl by lia. reflexivity.
     + rewrite Z.pow2_bits_false by lia. symmetry;apply Z.eqb_neq;lia. }
 assert (Z0:models d st 32 (RV.lit 32 0) (fun _=>false)) by (exists 0;split;[reflexivity|intros;apply Z.bits_0]).
 assert (Ones:models d st 32 (RV.lit 32 (2^32-1)) (fun _=>true)).
 { exists (Z.ones 32). split;[reflexivity|intros;apply Z.ones_spec_low;lia]. }
 pose proof (relay d st _ 32 _ _ H ltac:(lia) D
  (mux d st 32 _ _ _ _ _ _ (tap_bit _ _ H _ _ _ B) T Z0)) as A0.
 unfold finished,NpcDeepTagRelay.label. fold (code l) x. destruct (flag st (done l)).
 - destruct (relay d st _ 32 _ _ H ltac:(lia) E (conjunction _ _ _ _ _ _ _ A0 Ones)) as [y [Y F]]. exists y;split;[exact Y|intros k K;rewrite (F k K),andb_true_r;reflexivity].
 - destruct (relay d st _ 32 _ _ H ltac:(lia) E (conjunction _ _ _ _ _ _ _ A0 Ones)) as [y [Y F]]. exists y;split;[exact Y|intros k K;rewrite (F k K),andb_true_r;reflexivity].
Qed.
End Pin.
End StqFastTypeQBReleasePins.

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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNextWaves.
Import SqNextWaves.
Module SqNextWaveCert.
Definition base u d := Pin (u+d) (pg (cell (u+d))) (ix (cell (u+d))).
Definition orig u := join 6 1 (ref (base u 6)) (ref (base u 7)).
Definition wide u xs := match xs with
 | [] => orig u | x::_ => ref (out6 x) end.
Definition low u xs := match xs with
 | [] => ref (base u 7) | x::_ => slice (out6 x) 6 0 1 end.
Definition src x := match source x with Some p => ref p | None => RV.lit 1 0 end.
Definition high x := ref (hi5 x).
Definition push x := join 6 1 (high x) (ref (lo1 x)).
Definition eqn f p w a :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k v false None y) => (k =? id p) && (v =? w) && same y (RV.resize w a)
 | _ => false end.
Definition check_mux f x q :=
 match f (pg (out6 x)) (ix (out6 x)) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast m (VExprCond a b d)) z)) =>
   (k =? id (out6 x)) && (w =? 6) && same m (RV.num 6) && same a (ref (enable x)) &&
   same b (push x) && same d q && same z (RV.lit 6 63)
 | _ => false end.
Definition typed f p w := seen f p (id p) w.
Definition source_ok f x := match source x with Some p => typed f p 1 | None => true end.
Fixpoint valid f u xs := match xs with
 | [] => typed f (base u 6) 5 && typed f (base u 7) 1
 | x::tl => typed f (enable x) 1 && typed f (hi5 x) 5 && source_ok f x &&
   eqn f (lo1 x) 1 (VExprBinOp VBinBOr (low u tl) (src x)) &&
   check_mux f x (wide u tl) && valid f u tl end.
Definition top xs := match xs with [] => 0 | x::_ => id (out6 x) end.
Definition check f b l :=
 (top (path b l) =? id (ev6 (route b l))) && valid f (start b l) (path b l).
Lemma checked : (let f := cache in forallb (fun b => forallb (check f b) (seq 0 16)) (seq 0 8)) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma certified b l : (b<8)%nat -> (l<16)%nat ->
 top (path b l) = id (ev6 (route b l)) /\ valid cache (start b l) (path b l) = true.
Proof.
 intros B L. pose proof checked as T. cbv zeta in T.
 rewrite forallb_forall in T. specialize (T b ltac:(apply in_seq;lia)).
 rewrite forallb_forall in T. specialize (T l ltac:(apply in_seq;lia)).
 unfold check in T. now rewrite andb_true_iff,Z.eqb_eq in T.
Qed.
End SqNextWaveCert.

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
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataLive.
Import StqDataMerge StqDataForward.

From Huma Require Import HumaDutWbRobMask HumaDutCsrPathBypass HumaDutGprPermitPins.
Import GprPermitFast.
Module CsrPathBypassCache.
Definition at_pin:=drives_b.
Definition test f s c p :=
  at_pin f (cmp p) 1 (VExprBinOp VBinEq (tap_expr 7 (a c)) (tap_expr 7 s)) &&
  at_pin f (gate p) 1 (la (optional 1 (v c)) (op (cmp p))) &&
  at_pin f (masked p) 32 (VExprBinOp VBinBAnd (optional 32 (x c)) (fill (op (gate p)))).
Definition combine f p tl:=
 match tl with
 | [] => (id (total p)=?id (masked p)) && Nat.eqb (page (total p)) (page (masked p)) && Nat.eqb (idx (total p)) (idx (masked p))
 | _ => at_pin f (total p) 32 (VExprBinOp VBinBOr (op (head tl)) (op (masked p)))
 end.
Fixpoint stages f s cs ps :=
 match cs,ps with
 | [],[] => true
 | c::cs,p::ps => test f s c p && combine f p ps && stages f s cs ps
 | _,_ => false end.
Lemma checked pages s cs ps : stages (WbRobMask.cache pages) s cs ps=true -> CsrPathBypass.stages s cs ps.
Proof.

 revert ps. induction cs as [|c cs IH];intros [|p ps] W;try discriminate;[exact I|].
 cbn [stages] in W. rewrite !andb_true_iff in W. destruct W as [[T G] D]. split.
 - unfold test in T. rewrite !andb_true_iff in T. destruct T as [[A B] C].
   apply drives_ok in A,B,C. unfold WbRobMask.eqn_at in A,B,C. rewrite WbRobMask.cache_ok in A,B,C.
   exact (conj A (conj B C)).
 - split;[|exact (IH ps D)]. destruct ps.
   + cbn [combine] in G. rewrite !andb_true_iff,!Nat.eqb_eq,Z.eqb_eq in G.
     unfold Arb.combine. destruct (total p),(masked p);cbn [id page idx] in G. destruct G as [[-> ->] ->]. reflexivity.
   + apply drives_ok in G. unfold WbRobMask.eqn_at in G. rewrite WbRobMask.cache_ok in G. exact G.
Qed.
End CsrPathBypassCache.

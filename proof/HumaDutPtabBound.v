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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount.
From Huma Require Import HumaDutPtabCredit.
From Huma Require Import HumaDutPtabCountEdge HumaDutPtabFlow HumaDutPtabPipeline HumaDutPtabIssue.
Module PtabBound.
Import PtabCredit PtabCount MatchDecodeBus.
Lemma number (x:bool) : 0<=Z.b2z x<=1.
Proof. destruct x;cbn;lia. Qed.
Lemma step d st : observed d st -> 0<=size st -> used st<=15 ->
 count st+Z.b2z (flag st 168251)+Z.b2z (flag st 172921)<=15.
Proof.
 intros H X U. destruct (PtabIssue.pins _ _ H) as [P R].
 pose proof (PtabFlow.permits st) as T.
 pose proof (number (flag st 168251)) as F.
 pose proof (number (r0 st)). pose proof (number (r1 st)).
 pose proof (number (take st)) as Y.
 unfold count. rewrite R. destruct (clear st) eqn:C.
 - rewrite P. rewrite !andb_false_r. cbn [andb negb Z.b2z] in *.
   destruct (take st);[destruct (T eq_refl);discriminate|]. change (0+Z.b2z (flag st 168251)+0<=15). lia.
 - rewrite P. cbn [negb]. rewrite !andb_true_r.
   assert (W:Z.b2z (r0 st && negb (flag st 168218))<=Z.b2z (r0 st)).
   { destruct (r0 st), (flag st 168218);cbn;lia. }
   assert (G:used st+Z.b2z (flag st 168251)<=15).
   { destruct (Z.eq_dec (used st) 15) as [E|D];[rewrite (PtabIssue.blocked _ _ H E C);cbn [Z.b2z]|];lia. }
   assert (B:0<=size st+Z.b2z (r1 st)-Z.b2z (take st)).
   { rewrite andb_true_r in P. destruct (take st);cbn [Z.b2z];[|lia].
     destruct (proj2 (T eq_refl)) as [D|D];[lia|rewrite D in P;rewrite <-P;cbn;lia]. }
   unfold used in *. rewrite Z.mod_small by lia. lia.
Qed.
Theorem maintained init env s j : DutTrace.legal init env s (S j) ->
 used (fst(s (S j)))<=15.
Proof.
 induction j as [|j IH];intro L;
 destruct (PtabPipeline.capture _ _ _ _ L) as [A B];
 unfold used;rewrite (proj1 (PtabCountEdge.transition _ _ _ _ L)),A,B.
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). cbn;lia.
 - destruct (powered _);[|cbn;lia]. cbn [andb].
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   exact (step d _ H (proj1 (proj1 (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto)))) (IH P)).
Qed.
Theorem capacity init env s j : DutTrace.legal init env s (S j) -> size (fst(s (S j)))<=15.
Proof.
 intro L. pose proof (maintained _ _ _ _ L) as V. unfold used in V.
 pose proof (number (r0 (fst(s (S j))))). pose proof (number (r1 (fst(s (S j))))). lia.
Qed.
End PtabBound.

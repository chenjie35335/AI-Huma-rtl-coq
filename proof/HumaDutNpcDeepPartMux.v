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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutNpcDeepPartSource HumaDutStqFastTypeScShift HumaDutStqFastTypeScBank.
From Huma Require Import HumaDutNpcDeepPartSelect HumaDutNpcDeepPartPeek HumaDutNpcDeepPartSC
 HumaDutStq HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRing.
Module NpcDeepPartMux.
Import ReadZero NpcDeepPartSelect StqFastTypeScShift.
Record path := Path {top:stage;mid:stage;low:stage;bottom:stage}.
Definition paths:=[Path (Stage (L 95504 246 129) (L 282684 247 394) (L 282683 417 183) (t (L 95119 221 692) 4 3))
  (Stage (L 95501 193 316) (L 282688 196 34) (L 282687 415 849) (t (L 95112 191 91) 4 3))
  (Stage (L 95499 160 397) (L 282694 161 449) (L 282693 412 1) (t (L 95105 157 287) 4 3))
  (Stage (L 95497 157 208) (L 282699 160 314) (L 282698 406 646) (t (L 95099 122 232) 4 3));
 Path (Stage (L 95494 246 128) (L 282703 247 393) (L 282702 417 184) (t (L 95119 221 692) 4 2))
  (Stage (L 95492 193 315) (L 282707 196 33) (L 282706 415 850) (t (L 95112 191 91) 4 2))
  (Stage (L 95490 160 396) (L 282711 161 448) (L 282710 412 2) (t (L 95105 157 287) 4 2))
  (Stage (L 95488 157 207) (L 282716 160 313) (L 282714 406 647) (t (L 95099 122 232) 4 2));
 Path (Stage (L 95485 246 127) (L 282720 247 392) (L 282719 417 185) (t (L 95119 221 692) 4 1))
  (Stage (L 95483 193 314) (L 282726 196 32) (L 282725 415 851) (t (L 95112 191 91) 4 1))
  (Stage (L 95481 160 395) (L 282730 161 447) (L 282729 412 3) (t (L 95105 157 287) 4 1))
  (Stage (L 95478 157 206) (L 282735 160 312) (L 282734 406 648) (t (L 95099 122 232) 4 1));
 Path (Stage (L 95476 246 126) (L 282739 247 391) (L 282738 417 186) (t (L 95119 221 692) 4 0))
  (Stage (L 95474 193 313) (L 282743 196 31) (L 282742 415 852) (t (L 95112 191 91) 4 0))
  (Stage (L 95471 160 394) (L 282747 161 446) (L 282746 412 4) (t (L 95105 157 287) 4 0))
  (Stage (L 95469 157 205) (L 282752 160 311) (L 282751 406 649) (t (L 95099 122 232) 4 0))].
Definition attached c i p :=
 step (top p) (mid p) /\ step (mid p) (low p) /\ step (low p) (bottom p) /\ first (bottom p) /\
 id (ExLoadMux.sc c)=id (sel (top p)) /\
 (forall st,NpcDeepPartPeek.target st i=word st (id (adr (top p)))) /\
 (forall st, pick st 7 (ExLoadMux.secondary (ExLoadMux.rob c))=NpcDeepPartPeek.owner st i).
Lemma table:Forall2 (fun c p=>attached c (fst p) (snd p)) ExLoadPaths.channels (List.combine (seq O 4) paths).
Proof.
 do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor.
Qed.
Theorem source init env s j n : DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in StqFastTypeQRWindow.window st ->
 NpcDeepJointSilent.branch st n -> ~NpcDeepPartSource.read_sc st n.
Proof.
 intros L J st W B (c&I&_&A&D).
 assert (Y:exists i p,(i<4)%nat /\ attached c i p).
 { assert (H0: exists x, In x (List.combine (seq O 4) paths) /\ attached c (fst x) (snd x)).
   { revert I. pose proof table as K. induction K as [|a b u v P K IH];[contradiction|].
     intros [E|E];[subst a;exists b;split;[now left|exact P]|destruct (IH E) as (z&M&G);exists z;split;[now right|exact G]]. }
   destruct H0 as [[i p] [M G]]. pose proof (in_combine_l _ _ _ _ M) as Z. apply in_seq in Z.
   exists i,p. split;[lia|exact G]. }
 destruct Y as (i&p&N&U&V&T&R&X&F&K).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite X in A. destruct (proj2 (proj2 (zero d st H _ _ U (zero d st H _ _ V
   (zero d st H _ _ T (primary d st H _ R))))) A) as [M E].
 pose proof (NpcDeepPartPeek.tag _ _ _ _ _ L N) as Eq. fold st in Eq. rewrite K,Eq,F,E in D.
 destruct (NpcDeepPartSC.selected _ _ _ _ L J M) as [P Q].
 destruct (W _ P Q) as (x&X0&C&Z&_).
 change (StqFastTypeQIdentity.stored st (target st)=Z.of_nat n) in D.
 unfold StqFastTypeQRing.store,StqFastTypeQRing.row,StqFastTypeQRing.idx in C.
 fold st in Z. rewrite <-Z,D,Nat2Z.id in C. destruct B as [B|[B|B]];rewrite B in C;discriminate.
Qed.
End NpcDeepPartMux.

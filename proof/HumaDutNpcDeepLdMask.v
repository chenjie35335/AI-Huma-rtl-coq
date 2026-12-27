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
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
Module NpcDeepLdMask.
Import ReadZero ExLoadQueue ExLoadPort.
Record channel:=Lane { fire:link; one:link; requests:link; previous:link; merged:link; data:lane }.
Definition mk i a b c d e:= Lane a b c d e (nth i ExLoadQueue.lanes (hd (Queue
 (Port a a a a a a a a) a a a a a (t a 4 0)) ExLoadQueue.lanes)).
Definition c0:=mk 0 (L 95512 298 1091) (L 95706 487 229) (L 282486 504 695) (L 282487 503 580) (L 232042 504 328).
Definition c1:=mk 1 (L 95510 298 1090) (L 95705 488 2) (L 282487 503 580) (L 282488 501 778) (L 232041 502 554).
Definition c2:=mk 2 (L 95508 298 1089) (L 95704 489 2) (L 282488 501 778) (L 282489 499 1) (L 232040 501 166).
Definition c3:=mk 3 (L 95506 298 1088) (L 95702 490 2) (L 282489 499 1) (L 0 0 0) (L 0 0 0).
Definition ports:=[c0;c1;c2;c3].
Definition ptr c:=addr (bank (data c)).
Definition shift l := VExprBinOp VBinShl (RV.cast 64 (RV.lit 1 1)) (VExprBinOp VBinMul (op l) (RV.num 1)).
Definition connected c :=
 let a:=data c in
 atwidth (fire c) 1 /\ atwidth (live_in a) 1 /\ atwidth (first a) 6 /\ atwidth (other a) 6 /\
 drives (ptr c) 6 (VExprCond (op (live_in a)) (op (first a)) (op (other a))) /\
 drives (one c) 64 (shift (ptr c)).
Lemma all : Forall connected ports.
Proof.
 do 4 (apply Forall_cons;[vm_compute;repeat constructor|]);constructor.
Qed.
Definition matched st q c := flag st (id (fire c)) && (address st (data c)=?q).
Definition compatible r (s:ExLoadObserver.lane) c :=
 (id (fire c)=?Stq.id (SqNextSensors.grant r)) &&
 (id (live_in (data c))=?id (live_in (snd s))) &&
 (id (first (data c))=?id (first (snd s))) &&
 (id (other (data c))=?id (other (snd s))).
Definition linked r (s:ExLoadObserver.lane) :=
 if Stq.id (SqNextSensors.packet r)=?id (ExLoadResponse.entry (fst (fst s)))
 then existsb (compatible r s) ports else true.
Lemma check : forallb (fun r=>forallb (linked r) ExLoadFinal.sources) SqNextSensors.ports=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected st q : NpcDeepLdControl.selected st q ->
 existsb (matched st q) ports=true.
Proof.
 intros (r&I&(p&J&Y&->)&_&F).
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) check r I) p J) as X.
 unfold linked in X. unfold LdOwnerRead.linked in Y. rewrite Y,Z.eqb_refl in X.
 apply existsb_exists in X as (c&M&T).
 unfold compatible in T. rewrite !andb_true_iff,!Z.eqb_eq in T. destruct T as [[[A B] C] D].
 apply existsb_exists. exists c. split;[exact M|]. unfold matched,address. now rewrite A,B,C,D,Z.eqb_refl,andb_true_r.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma position c:connected c -> word st (id (ptr c))=address st (data c).
Proof.
 intros (_&G&I&J&A&_).
 pose proof (LoadLogic.mux _ _ H _ _ _ 6 _ _ _ _ _ _ A ltac:(lia) (tap_bit _ _ H _ _ _ G)
    (PhysicalPc.get _ _ H _ _ _ _ I) (PhysicalPc.get _ _ H _ _ _ _ J)) as M.
 exact (ExLoadMux.write d st H _ _ _ (width_of _ _ _ A) (proj2 M)).
Qed.
Lemma shifted l a:atwidth a 6 -> drives l 64 (shift a) -> word st (id l)=Z.shiftl 1 (word st (id a)).
Proof.
 intros W D. destruct (PhysicalPc.get d st H _ _ _ _ W) as [T X].
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,shift,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
 set (u:=word st (id a)) in *. change (0<=u<64) in T.
 assert (A:u=Z.of_nat (Z.to_nat u)) by lia.
 assert (K:(Z.to_nat u<64)%nat) by lia. rewrite A. remember (Z.to_nat u) as i.
 do 64 (destruct i;[reflexivity|]). lia.
Qed.
Lemma mask c q : connected c -> 0<=q<64 ->
 Z.testbit (word st (id (one c))) q=(address st (data c)=?q).
Proof.
 intros C Q. pose proof C as (_&_&_&_&A&D). rewrite (shifted _ _ (width_of _ _ _ A) D),(position _ C).
 rewrite Z.shiftl_spec by lia.
 destruct (address st (data c)=?q) eqn:Y.
 - apply Z.eqb_eq in Y. rewrite Y,Z.sub_diag. reflexivity.
 - apply Z.eqb_neq in Y. destruct (q-address st (data c)) eqn:E;[lia|destruct p;reflexivity|reflexivity].
Qed.
End Circuit.
End NpcDeepLdMask.

From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree.
From Huma Require Import HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutGprPermitPins HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutStqFastTypeQBWakePins HumaDutStqFastTypeQBWakeSelect.
Import Bus StqFastTypeQBWakePins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutStqFastTypeQBWakeEdge HumaDutCapture.
Import StqFastTypeQBWakeEdge NativeStore.
From Huma Require Import HumaDutStqFastTypeQBWakeBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWakeHistory HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite HumaDutSelect.
From Huma Require Import HumaDutStqFastTypeQBWakeMask HumaDutStqFastTypeQBWakePort HumaDutStqFastTypeQBDGate HumaDutStqFastTypeQBStdCause HumaDutStqFastTypeQBStdCompact HumaDutStqFastTypeQOrigin.
Module StqFastTypeQBWakeCompact.
Import StqFastTypeQBStdTree StqFastTypeQBStdCause StqFastTypeQBStdSlots StqFastTypeQBWakeBus StqFastTypeQBWakePort.
Module B:=StqFastTypeQBStdBus.
Definition busy i:=nth i [222696;222719;222753;222796;222850;222915;222988;223071] 0.
Lemma busy_tap i:(i<8)%nat -> exists u,B.field (compact i) 124 1=Some (Some u) /\ offset u=None /\ key u=busy i.
Proof. do 8 (destruct i;[intro;eexists;split;[reflexivity|split;reflexivity]|]);lia. Qed.
Lemma root l : (l<4)%nat -> id (src l)=id (StqFastTypeQBStdTree.root (StqFastTypeQBStdCompact.ports l)).
Proof. do 4 (destruct l;[reflexivity|]);lia. Qed.
Local Opaque compact.
Lemma compressed d st i l b :
 observed d st -> (i<16)%nat -> (l<4)%nat -> (b<8)%nat ->
 route st (StqFastTypeQBStdWrite.ports i) l -> route st (StqFastTypeQBStdCompact.ports l) b ->
 forall n,0<=n<168 -> Z.testbit (word st (id (src l))) n=Z.testbit (B.val st (compact b)) n.
Proof.
 intros H I L0 K S Q n N. rewrite (root _ L0). apply eq_true_iff_eq.
 rewrite (StqFastTypeQBDGate.compress _ _ H _ _ L0 N).
 split.
 - intros (c&C&Y&X).
   pose proof (StqFastTypeQBDUnique.compact _ _ _ _ _ H I K C
      (ex_intro _ l (conj L0 (conj S Q))) (ex_intro _ l (conj L0 (conj S Y)))) as Eq. subst c. exact X.
 - intro X. exists b;auto.
Qed.
Theorem gate d st i b : observed d st -> (i<16)%nat -> (b<8)%nat ->
 dispatched st i b -> StqFastTypeQOrigin.kind st b=6 -> incoming st i=false ->
 flag st (busy b)=false \/ awakened st (word st (StqFastTypeQBDTag.operand b))=true.
Proof.
 intros H I K (l&L0&S&Q) Y W.
 pose proof (compressed _ _ _ _ _ H I L0 K S Q) as C.
 pose proof (StqFastTypeQBWakeMask.chosen _ _ _ _ H I L0 S W) as A.
 pose proof (ask _ _ _ H L0 A) as P. cbv zeta in P.
 rewrite (C 127 ltac:(lia)), (C 124 ltac:(lia)) in P.
 pose proof (StqFastTypeQBDTag.used _ _ _ H K Y) as U.
 rewrite <- Reclaim.extract in P by lia.
 specialize (P (proj2 (Z.eqb_eq _ _) U)).
 destruct P as [D|D].
 - left. destruct (busy_tap _ K) as (v&F&G&E).
   destruct (proj1 (lane _ K)) as [V B0].
   pose proof (B.slice _ _ _ 124 1 _ H V ltac:(lia) ltac:(lia) ltac:(lia) F) as J.
   unfold B.read,pick in J. rewrite G,E in J. unfold flag. rewrite <-J.
   rewrite <-Reclaim.extract in D by lia. exact D.
 - right. destruct (proj1 (StqFastTypeQBDTag.fields _ K)) as (v&F&G&E).
   destruct (proj1 (lane _ K)) as [V B0].
   pose proof (B.slice _ _ _ 147 7 _ H V ltac:(lia) ltac:(lia) ltac:(lia) F) as J.
   unfold B.read,pick in J. rewrite G,E in J. rewrite <-J.
   assert (Z:StqWrite.cut (word st (id (src l))) 147 7=StqWrite.cut (B.val st (compact b)) 147 7).
   { apply Z.bits_inj. intro r. unfold StqWrite.cut. rewrite !MatchDiagTrace.slice_bits by lia.
     destruct ((r<?0)||(7<=?r)) eqn:R;[reflexivity|]. rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in R. apply C;lia. }
   rewrite <-Z. exact D.
Qed.
End StqFastTypeQBWakeCompact.

From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutStq HumaDutReadRoute.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPc.

Import ReadZero LoadLogic.

From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutNpcDeepLdIqS2Record.

From Huma Require Import HumaDutPtwNextRoute HumaDutPipelineWriteArbiter HumaDutMatchDecodeBus.
Module PipelineWriteRoute.
Import PipelineWriteArbiter.
Definition probe st:=flag st 330521=true /\ word st 328689=1 /\ word st 271575<>1.
Definition walker st:=PtwAddress.grant st=true /\ PtwAddress.issue st=true /\ word st 328689=2 /\ word st 271575<>2.
Lemma outcome d st:observed d st -> routed d st -> flag st 177400=true -> probe st \/ walker st.
Proof.
 intros H U F.
 pose proof (NpcDeepLdIqS2Record.reduce _ _ (L 328689 809 76) (L 177400 809 222) H
  ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as Y.
 change (flag st 177400=negb (word st 328689=?0)) in Y.
 pose proof (result d st H U) as X.
 unfold selected in X. rewrite F in Y.
 destruct (icache st) eqn:A.
 - apply andb_prop in A as [A B]. apply negb_true_iff,Z.eqb_neq in B. left. exact (conj A (conj X B)).
 - destruct (walk st) eqn:B;[|rewrite X in Y;discriminate].
   apply andb_prop in B as [B C]. apply negb_true_iff,Z.eqb_neq in C. right.
   assert (G:PtwAddress.grant st=true).
   { pose proof (PhysicalPc.get _ _ H 328689 2 809 76 ltac:(vm_compute;auto)) as O.
     pose proof (equal _ _ H 177408 809 224 2 (node 328689) (RV.lit 2 2) _ 2
       ltac:(vm_compute;reflexivity) O ltac:(split;[lia|reflexivity])) as W.
     unfold PtwAddress.grant. rewrite (ReadRoute.bit_value _ _ _ _ W),X. reflexivity. }
   exact (conj G (conj (PtwRoute.grant_issues _ _ H U G) (conj X C))).
Qed.
Lemma opposite init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true -> flag (fst(s j)) 177400=true -> flag (fst(s(S j))) 177400=true ->
 (probe (fst(s j)) /\ walker (fst(s(S j)))) \/ (walker (fst(s j)) /\ probe (fst(s(S j)))).
Proof.
 intros L R A B. destruct (Stq.on_trace _ _ _ _ L) as (d&H&U).
 destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (e&K&V).
 pose proof (NpcDeepLdIqS2Record.transfer _ _ _ _ NpcDeepLdIqS2Record.owner 2 L ltac:(lia)
   (proj1 NpcDeepLdIqS2Record.check)) as T.
 change (word (fst(s(S j))) 271575=if MatchDecodeBus.powered (env j) then word (fst(s j)) 328689 else 0) in T.
 destruct (outcome _ _ K V A) as [P|P];destruct (outcome _ _ H U B) as [Q|Q];[|left;auto|right;auto|].
 - destruct P as (_&X&_). destruct Q as (_&_&Y). rewrite R,X in T. congruence.
 - destruct P as (_&_&X&_). destruct Q as (_&_&_&Y). rewrite R,X in T. congruence.
Qed.
End PipelineWriteRoute.

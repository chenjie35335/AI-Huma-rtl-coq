From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
Module PipelineDataTag.
Import LoadLogic HumaNative ArbBus PtwDPaths PtwDChoice Select NpcDeepStaTlbSource NpcDeepLoadTlbPort PipelineDataRelay.
Lemma begin_tag d st (H:observed d st) : sense st (90061,0)=true -> word st 236237=word st 271558.
Proof.
 change (sense st (place (fulltap (L 90061 130 1129)) 0)=true -> word st 236237=word st 271558).
 rewrite (sense_of _ _ (L 90061 130 1129) H ltac:(vm_compute;auto)). intro A90061.
 pose proof (proj1 (PtwDirect.hit _ _ H 90061 130 1129 90060 90058 104 724 129 697 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90061)) as A90060.
 pose proof (proj1 (PtwDirect.hit _ _ H 90060 104 724 90033 90059 94 951 11 220 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90060)) as A90033.
 pose proof (proj2 (PtwDirect.hit _ _ H 90033 94 951 90031 90032 42 354 11 205 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90033)) as M.
 pose proof (PtwHit.equal _ _ H 90032 11 205 20 (node 271558) (node 236237) _ _
    ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 271558 20 874 306 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 236237 20 849 265 ltac:(vm_compute;auto))) as E.
 rewrite (ReadRoute.bit_value _ _ _ _ E) in M. symmetry. now apply Z.eqb_eq.
Qed.
Definition cmp i:=nth i [L 90524 541 335;L 91071 541 696;L 91616 542 279;L 92144 542 638;L 92686 512 374;L 93227 512 665;L 93953 513 1] (L 0 0 0).
Lemma match_pin i:(i<7)%nat -> id (cmp i)=matched i /\
 drives (cmp i) 1 (VExprBinOp VBinEq (node 271558) (tap_expr 20 (vpn (port i)))) /\ proper 20 (vpn (port i)).
Proof. intro I. do 7 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma found d st i (H:observed d st) (I:(i<7)%nat): sense st (matched i,0)=true -> pick st 20 (vpn (port i))=word st 271558.
Proof.
 destruct (match_pin _ I) as [R [C D]]. rewrite <- R.
 pose proof (PtwHit.equal _ _ H _ _ _ 20 (node 271558) (tap_expr 20 (vpn (port i))) _ _ C
    (PhysicalPc.get _ _ H 271558 20 874 306 ltac:(vm_compute;auto)) (Bus.good_tap _ _ H 20 _ ltac:(lia) D)) as E.
 change (sense st (place (fulltap (cmp i)) 0)=true -> pick st 20 (vpn (port i))=word st 271558).
 rewrite (sense_of _ _ _ H (width_of _ _ _ C)),(ReadRoute.bit_value _ _ _ _ E).
 intros M. symmetry. now apply Z.eqb_eq.
Qed.
End PipelineDataTag.

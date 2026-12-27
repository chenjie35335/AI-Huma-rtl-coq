From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages.
Module InputDecl.
Lemma domain ins outs :
  exists b,
  declsVAnsiPortDecls (port_list
    (map (RV.port VPortDirectionInput) ins ++
     map (fun e => RV.port VPortDirectionOutput (RV.lhs e,RV.width e)) outs)) HMapEmpty = Sret b /\
  HMapStrEmpty b /\ forall k, In k (map fst ins) -> NS.declared b k.
Proof.
  destruct (collect_ports VPortDirectionInput (fun x => x) ins
    (map (fun e => RV.port VPortDirectionOutput (RV.lhs e,RV.width e)) outs)
    HMapEmpty I) as [a [A E]].
  destruct (collect_ports VPortDirectionOutput (fun e => (RV.lhs e,RV.width e)) outs
    [] a (proj1 A)) as [b [[B C] T]]. rewrite app_nil_r in T.
  exists b. split; [exact (eq_trans E T)|]. split; [exact B|].
  intros k M. exact (C k (or_introl (proj2 A k (or_intror M)))).
Qed.
Lemma declared clk ins outs ps rows m :
  RV.circuit clk (map (fun e => (RV.lhs e,RV.width e)) ins) outs ps = Some m ->
  unpack_pages ps = Some rows ->
  forall k, In k (map RV.lhs ins) -> NS.declared (declsVModuleDecl m) k.
Proof.
  destruct outs as [|h tl]; [discriminate|].
  unfold RV.circuit. destruct (fold_right _ _ ps) as [body|] eqn:B; [|discriminate].
  intros M R k J. inversion M; subst m.
  destruct (domain (map (fun e => (RV.lhs e,RV.width e)) ins) (h::tl)) as [a [A [S P]]].
  destruct (body_domain clk rows (tl++[h]) a S) as [b [G [_ C]]].
  pose proof (NS.body_items _ _ _ _ _ R B) as T. rewrite NS.output_items in T.
  rewrite <- T in G. apply collected_native in G.
  unfold declsVModuleDecl. cbn [declsVParamPorts]. unfold port_list in A.
  cbn [map] in A. rewrite A,G. apply C. left. apply P. now rewrite map_map.
Qed.
End InputDecl.

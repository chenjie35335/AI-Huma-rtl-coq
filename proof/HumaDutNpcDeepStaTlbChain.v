From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutExLoadMux HumaDutPack.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDPaths HumaDutPtwNextDSolve.
Import PtwDrobCheck PtwDPaths.

Module NpcDeepStaTlbChain.
Definition ctrl:= (tap*bool)%type.
Definition routewire:= (link*link)%type.
Fixpoint agree st (xs:list ctrl):Prop:=match xs with
 |[]=>True
 |(t,b)::ys=>sense st (place t 0)=b /\ agree st ys end.
Definition mux (w:Z) x (b:bool) a l:=VExprCond (tap_expr 1 x)
 (if b then op a else op l) (if b then op l else op a).
Fixpoint outer (a:link) (xs:list routewire):=match xs with []=>a|(k,_)::ys=>outer k ys end.
Fixpoint check f g w (a:link) (cs:list ctrl) (xs:list routewire):=match cs,xs with
 |[],[]=>true
 |(t,b)::ds,(k,l)::ys=>tapb f t 1 && inputb g l && lineb f k w false (mux w t b a l) && check f g w k ds ys
 |_,_=>false end.
Lemma restore ps qs w a cs xs:
 check (cache cells ps) (cache inputs qs) w a cs xs=check cell ext w a cs xs.
Proof.
 revert a xs. induction cs as [|[t b] ds IH];intros a [|[k l] ys];try reflexivity.
 cbn [check]. rewrite IH,(PtwDSolve.tap_eq ps). unfold inputb,lineb,cell,ext. now rewrite !cache_ok.
Qed.
Lemma read d st w a cs xs:observed d st -> routed d st -> 0<w -> atwidth a w ->
 check cell ext w a cs xs=true -> agree st cs ->
 word st (id (outer a xs))=word st (id a).
Proof.
 intros H U W. revert a xs. induction cs as [|[t b] ds IH];intros a [|[k l] ys] A;try discriminate;[reflexivity|].
 cbn [check agree]. rewrite !andb_true_iff. intros [[[T I] K] X] [C Y].
 apply line_ok in K. cbn [outer]. rewrite (IH k ys (width_of _ _ _ K) X Y).
 destruct (U _ _ _ (input_ok _ I)) as [v D]. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [Q P].
 pose proof (PtwDPaths.ctrl _ _ H t (tap_ok _ _ T)) as E. rewrite C in E.
 apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ K)).
 apply (Frame.compute _ _ H _ _ _ _ _ _ K). apply Pack.resize_same;[exact W|exact Q|].
 unfold mux,ev. cbn [evalExpr]. fold (ev d st). rewrite E. destruct b;unfold ev,op,node,rd in *;cbn [evalExpr];rewrite P,D;reflexivity.
Qed.
End NpcDeepStaTlbChain.

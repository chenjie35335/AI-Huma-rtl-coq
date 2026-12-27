From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.

From Huma Require Import HumaDutExDivZero.

From Huma Require Import HumaDutPipelineDcwCone.
From Huma Require Import HumaDutPipelineDcwCert HumaDutPipelineDcw.
Module PipelineLoadPaMissCert.
Import PipelineDcwCone ExDivZero.
Definition guards (i:nat):list (Z*bool):=
 match i with
 |14%nat=>[(94118,false);(94119,true);(245573,true)]
 |15%nat=>[(94164,false);(94165,true);(245584,true)]
 |16%nat=>[(94209,false);(94210,true);(245595,true)]
 |_=>[(94254,false);(94255,true);(245606,true)]
 end.
Definition pages i:=let x:=Z.of_nat i-14 in
 [(521,[109+4*x]);(518,[996+4*x])]++PipelineDcwCert.pages i.
Definition above i:=firstn 5 (PipelineDcwCert.high i).
Definition mid i:=firstn 5 (PipelineDcwCert.low i).
Definition lo i:=firstn 5 (PipelineDcwCert.last i).
Definition low i (j:Z):=let ' ((a,b),c):=PipelineDcw.at_code i in [(c,j);(c-1,j);(c+3,j);(c+2,j);(c+1,j)].
Definition test i:=let m:=prepare (pages i) in let g:=guards i in
 proof m g false (above i) && proof m g true (mid i) && proof m g false (lo i) &&
 forallb (fun j=>proof m g false (low i (Z.of_nat j))) (seq 0 9).
Lemma cert i:(14<=i<18)%nat -> test i=true.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;reflexivity.
Qed.
End PipelineLoadPaMissCert.

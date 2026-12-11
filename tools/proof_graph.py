"""Validate the D05 proof graph and browse dependencies of an exact Lean name."""

import argparse
import json
from pathlib import Path


def load_graph(path, permitted_axioms):
    graph = json.loads(path.read_bytes())
    if graph["schema"] != "d05-lean-proof-dependencies-v1":
        raise ValueError("Wrong graph schema")
    nodes = {}
    edges = 0
    axioms = set()
    for node in graph["nodes"]:
        name, deps = node["name"], node["dependencies"]
        if name in nodes or len(deps) != len(set(deps)):
            raise ValueError(f"Duplicate declaration or edge for {name}")
        nodes[name] = node
        edges += len(deps)
        if node["axiom"]:
            axioms.add(name)
    if len(nodes) != graph["node_count"] or edges != graph["edge_count"]:
        raise ValueError("Graph totals do not match the records")
    if axioms - permitted_axioms:
        raise ValueError(f"Unexpected axioms: {sorted(axioms - permitted_axioms)}")
    todo = list(graph["roots"])
    if not todo or len(todo) != len(set(todo)):
        raise ValueError("Missing or duplicate graph roots")
    reachable = set()
    while todo:
        name = todo.pop()
        if name in reachable:
            continue
        if name not in nodes:
            raise ValueError(f"Dangling graph declaration: {name}")
        reachable.add(name)
        todo.extend(nodes[name]["dependencies"])
    if len(reachable) != len(nodes):
        raise ValueError("Graph includes declarations unreachable from its roots")
    return graph, nodes, axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("--declaration", help="Print this declaration and its direct dependencies")
    args = parser.parse_args()
    config = json.loads(Path("comparator.json").read_bytes())
    graph, nodes, axioms = load_graph(args.graph, set(config["permitted_axioms"]))
    if args.declaration is not None:
        if args.declaration not in nodes:
            raise ValueError(f"Unknown declaration: {args.declaration}")
        print(json.dumps(nodes[args.declaration], indent=2))
    else:
        print(f"PASS: {len(graph['roots'])} roots, {len(nodes)} declarations, "
              f"{graph['edge_count']} edges, axioms: {', '.join(sorted(axioms))}")


if __name__ == "__main__":
    main()

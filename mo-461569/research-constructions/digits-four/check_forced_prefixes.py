"""Exhaust the small-index continuations in classification.txt."""


def initial_state(digits):
    carry=mass=0
    for column in range(len(digits)):
        total=carry+sum(digits[i]*digits[column-i] for i in range(column+1))
        mass+=total%10
        carry=total//10
    return carry,mass


def continuations(prefix, stop):
    carry,mass=initial_state(prefix)
    states=[(tuple(prefix),carry,mass)]
    visited=0
    for column in range(len(prefix),stop+1):
        next_states=[]
        for digits,carry,mass in states:
            for value in range(5):
                candidate=digits+(value,)
                total=carry+sum(candidate[i]*candidate[column-i] for i in range(column+1))
                outgoing=total//10
                used=mass+total%10
                highest_root=max(i for i,a in enumerate(candidate) if a)
                needs_higher=outgoing>0 or 2*highest_root>column
                visited+=1
                if used<=9-int(needs_higher):
                    next_states.append((candidate,outgoing,used))
        states=next_states
        if not states:
            break
    return states,visited


if __name__ == "__main__":
    cases=[
        ([1,2,4],5),
        ([1,0,2,0,4],8),
        ([1,2,3,4],7),
        ([1,0,2,0,3,1,4,2],9),
        ([1,0,2,0,3,0,4,4],15),
    ]
    for prefix,stop in cases:
        states,checked=continuations(prefix,stop)
        assert not states,(prefix,states)
        print(f"prefix={prefix}, last column={stop}, digit trials={checked}, no continuation")
